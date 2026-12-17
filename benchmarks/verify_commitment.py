#!/usr/bin/env python3
"""Create a public filing and a private opening, or verify a revealed prediction.

No network access. Supply the manifest digest from the independent receipts.
This program does not authenticate a timestamp, score a prediction or establish
that the target was blind. See README.md for those parts of the protocol.
"""

import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import secrets
import sys

VERSION = "recognition-physics/commitment/v1"
DOMAIN = VERSION.encode("ascii") + b"\x00"
TRACKS = ("folding", "binding", "distinction-one")
LABEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,95}")
HEX = re.compile(r"[0-9a-f]{64}")
FIELDS = {"version", "track", "round", "entrant", "case", "spec_sha256", "input_sha256"}


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False).encode("ascii")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def file_digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.digest()


def validate(meta):
    check(set(meta) == FIELDS and all(type(v) is str for v in meta.values()),
          "invalid metadata fields")
    check(meta["version"] == VERSION and meta["track"] in TRACKS,
          "unknown version or track")
    for key in ("round", "entrant", "case"):
        check(LABEL.fullmatch(meta[key]), "invalid " + key)
    for key in ("spec_sha256", "input_sha256"):
        check(HEX.fullmatch(meta[key]), "invalid " + key)


def seal(meta, salt, prediction_hash):
    validate(meta)
    check(len(salt) == 32 and len(prediction_hash) == 32, "invalid opening size")
    commitment = digest(DOMAIN + digest(encode(meta)) + salt + prediction_hash)
    return encode(dict(meta, commitment=commitment.hex())) + b"\n"


def verify(raw, anchor, salt, spec_hash, input_hash, prediction_hash):
    check(HEX.fullmatch(anchor), "expected a lowercase SHA-256 digest")
    check(hmac.compare_digest(digest(raw).hex(), anchor), "manifest differs from anchor")
    obj = json.loads(raw.decode("ascii"))
    check(type(obj) is dict and raw == encode(obj) + b"\n", "noncanonical manifest")
    commitment = obj.pop("commitment", None)
    check(type(commitment) is str and HEX.fullmatch(commitment), "invalid commitment")
    validate(obj)
    check(obj["spec_sha256"] == spec_hash.hex(), "specification mismatch")
    check(obj["input_sha256"] == input_hash.hex(), "input mismatch")
    check(hmac.compare_digest(raw, seal(obj, salt, prediction_hash)), "opening mismatch")
    return obj


def write_new(path, data, mode):
    # O_EXCL refuses existing files and symlinks, including dangling symlinks.
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, mode)
    with os.fdopen(fd, "wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def create_files(args):
    meta = {"version": VERSION, "track": args.track, "round": args.round,
            "entrant": args.entrant, "case": args.case,
            "spec_sha256": file_digest(args.spec).hex(),
            "input_sha256": file_digest(args.input).hex()}
    salt = secrets.token_bytes(32)
    raw = seal(meta, salt, file_digest(args.prediction))
    check(args.opening.resolve() != args.manifest.resolve(), "choose distinct output paths")
    check(not os.path.lexists(args.manifest), "manifest path exists")
    write_new(args.opening, salt, 0o600)
    write_new(args.manifest, raw, 0o644)
    print(digest(raw).hex())


def verify_files(args):
    with args.manifest.open("rb") as stream:
        raw = stream.read(4097)
    check(len(raw) <= 4096, "oversized manifest")
    with args.opening.open("rb") as stream:
        salt = stream.read(33)
    meta = verify(raw, args.anchor_sha256, salt, file_digest(args.spec),
                  file_digest(args.input), file_digest(args.prediction))
    print("MATCH", meta["track"], meta["round"], meta["entrant"], meta["case"])


def self_test():
    spec, inp, pred = map(digest, (b"rules", b"case input", b"answer\x00\n"))
    salt = bytes(range(32))
    meta = {"version": VERSION, "track": "folding", "round": "example",
            "entrant": "example-team", "case": "001",
            "spec_sha256": spec.hex(), "input_sha256": inp.hex()}
    raw = seal(meta, salt, pred)
    anchor = digest(raw).hex()
    # The fixed vector also detects changes to serialization or byte order.
    check(anchor == "2b952ede192ac831d270a79184fda0a15266f3175a9db3e8efe2461bd792f307",
          "v1 digest differs from the reference vector")
    check(verify(raw, anchor, salt, spec, inp, pred) == meta, "round trip failed")
    check(raw != seal(meta, salt[::-1], pred), "salt has no effect")

    def reject(data=raw, pin=anchor, opening=salt, rules=spec, target=inp, answer=pred):
        try:
            verify(data, pin, opening, rules, target, answer)
        except ValueError:
            return
        raise ValueError("accepted a changed test vector")

    reject(pin="0" * 64)
    reject(opening=salt[::-1])
    reject(opening=salt[:-1])
    reject(answer=digest(b"answer\x00"))
    reject(rules=inp)
    reject(target=spec)
    # Even replacing the receipt cannot transplant an opening to a different case.
    swapped = raw.replace(b'"001"', b'"002"')
    reject(data=swapped)
    reject(data=swapped, pin=digest(swapped).hex())
    duplicate = b'{"case":"999",' + raw[1:]
    reject(data=duplicate, pin=digest(duplicate).hex())
    print("Self-test passed")


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("create", help="write new files and print the manifest hash")
    reveal = commands.add_parser("verify", help="compare to a previously anchored manifest")
    commands.add_parser("self-test", help="exercise round trip and tamper rejection")
    for sub in (create, reveal):
        for name in ("spec", "input", "prediction", "manifest", "opening"):
            sub.add_argument("--" + name, type=Path, required=True)
    create.add_argument("--track", choices=TRACKS, required=True)
    for name in ("round", "entrant", "case"):
        create.add_argument("--" + name, required=True)
    reveal.add_argument("--anchor-sha256", required=True)
    args = parser.parse_args(["self-test"] if argv == ["--self-test"] else argv)
    if args.command == "self-test":
        self_test()
    elif args.command == "create":
        create_files(args)
    else:
        verify_files(args)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (OSError, ValueError, RecursionError) as error:
        print("ERROR", error, file=sys.stderr)
        sys.exit(1)
