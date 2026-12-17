# Prospective blind benchmarks

What could an entrant predict before its team had access to the answers? The earliest eligible filing for each entrant and case wins priority, even if a later answer would score better. An independent evaluator scores that first submission and publishes every outcome.

## Freeze the round

Before distributing inputs, publish a signed roster and a versioned specification. Assign stable entrant identities and case IDs. Fix the input bytes, output schema, allowed information, exclusion rules, filing cutoff, reveal deadline, scoring code and version, metrics, baselines, aggregation, uncertainty method and penalties for missing answers. Name the custodian of the hidden answers and how disputes will be resolved. Commit to the full case list and to the answer key if it already exists.

| Track | Filed output | Decisions to make before filing |
| --- | --- | --- |
| Protein folding (`folding`) | One fixed prediction per assigned case | Target identity, permitted inputs, reference release, comparison metric and missing-output rule |
| Molecular binding (`binding`) | One value or label per case | Endpoint, units, blinded reference source, uncertainty and treatment of ties or censored results |
| Distinction One (`distinction-one`) | An answer to each sealed evaluation item | Prompt version, permitted context, answer format, rubric and independent adjudication |

The evaluator withholds answers and any metadata that could reveal them. Screen for prior access, duplicates and overlap under the published rules. Disclose any exposure discovered later. Report affected cases separately from the blind result. Development examples, retrospective fits and internal reviews have their own denominators.

## File first

1. Freeze the prediction as exact bytes. The tool below creates a public manifest and a private opening with a fresh random salt. Store the prediction and opening privately until reveal. Use opaque public identifiers. Specification and input digests are public. For confidential inputs, use a public descriptor that the organizer has bound to the private input.
2. Sign the manifest digest under the registered entrant identity. File the signed digest and exact manifest in the round's append-only registry. Anchor that same digest in [ni](https://distinction.one/ni/) and obtain an independent external timestamp over it, such as a signed RFC 3161 token. Retain the signed entry, inclusion proof, log checkpoint and timestamp evidence. Publish only authorized metadata and commitments.
3. Verify the signer, case assignment, schema, specification and input hashes, both anchors and the registry order. Both anchors and the registry entry must predate the cutoff and any answer exposure. Use the latest of the three verified times as the filing time. Resolve ties by the registry's signed sequence number. Reject contradictory or incomplete evidence. A local clock gives no priority.
4. The filing key is the registered entrant, track, round and case. The earliest eligible manifest for that key fixes the only answer that can score. Log all duplicate and late attempts. Withdrawal, failure to open, a malformed prediction or a miss consumes the original slot. No replacement, alternate identity or selection among multiple openings is allowed.

A filing is prospective only when both timing and blindness are established. Sign the frozen filing list before the answer release. If a round uses a batch file, bind all assigned IDs to that batch in advance and forbid overlapping submissions.

## Reveal and score once

After submissions are locked, release or independently inspect the frozen truth and obtain the exact prediction bytes and salt for each filing. Compare each manifest with the independently anchored digest, verify the opening and apply the frozen scoring code. For restricted inputs or outputs, an independent evaluator performs these steps privately and publishes a signed result with the relevant digests and limitations on public reproducibility.

Publish a row for **every assigned case**, including misses, missing filings, invalid or late openings, withdrawals and exclusions. Give the filing evidence, status, score or reason for no score, reference version and any penalty. Publish the full denominator, coverage, aggregate, uncertainty, baseline comparison and all deviations. Report unresolved truth as pending. Preserve earlier scorecards and append corrections with reasons. A new attempt belongs to a new round with fresh hidden cases.

The submission interface returns only a receipt. It offers no prediction service, exploratory queries, intermediate scores, hints, rankings or retries after feedback. Neither the manifest nor the scorecard requires a recipe, implementation, private parameters or intermediate calculations. Limit disclosure to authorized evidence and final outputs. The offline verifier never contacts an evaluator.

## Create and verify a filing

Use Python 3.9 or later. There are no third-party dependencies. Run from this directory with the frozen specification, public input file and private output file already present. Substitute the identifiers assigned for your round.

```sh
python3 verify_commitment.py self-test

python3 verify_commitment.py create \
  --track folding --round demo-1 --entrant team-a --case case-001 \
  --spec rules.json --input case.bin --prediction answer.bin \
  --manifest filing.json --opening opening.bin
```

The command prints the lowercase SHA-256 digest of `filing.json`. File that digest using the steps above. The 32-byte `opening.bin` is private. On POSIX it is created with owner-only permissions. Existing outputs are never overwritten. The utility neither submits the filing nor issues a timestamp.

At reveal, set `ANCHOR_SHA256` to the digest recovered from the independently verified receipts. Never calculate it from a manifest delivered at reveal.

```sh
python3 verify_commitment.py verify \
  --anchor-sha256 "$ANCHOR_SHA256" \
  --spec rules.json --input case.bin --prediction answer.bin \
  --manifest filing.json --opening opening.bin
```

Exit status zero and `MATCH` confirm the bytes and opening. Compare the printed track, round, entrant and case against the signed roster. Failure returns a nonzero status. A match alone says nothing about who filed, when, prior access, the quality of an answer or its score.

## Byte format for independent verification

Let `H` be SHA-256 returning 32 raw bytes. Let `J` serialize a flat JSON object with ASCII keys sorted lexicographically, ASCII string values, no extra whitespace and no trailing newline. Labels begin with a letter or digit and contain at most 96 ASCII letters, digits, dots, underscores or hyphens. Hexadecimal strings use lowercase.

* Metadata `M` has exactly seven fields. They are `version` (the literal `recognition-physics/commitment/v1`), `track`, `round`, `entrant`, `case`, `spec_sha256` and `input_sha256`. The last two are hex digests of the exact input files.
* The commitment is the hex encoding of `H(domain || H(J(M)) || salt || H(prediction))`. The domain is the ASCII version string followed by one zero byte. The salt is 32 random bytes. The prediction hash occurs only inside the salted commitment.
* Add the field `commitment` to `M`, serialize with `J` and append exactly one line feed. Anchor the hex digest of these complete manifest bytes. Files are read in binary mode with no text conversion. Duplicate fields and alternative encodings are rejected.
