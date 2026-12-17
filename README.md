# Recognition Physics

Machine-verified Lean 4 proofs of the Recognition Physics forcing chain, 8-point discrete Fourier wave algebra, fundamental physics modules, and physical bond-ledger ethics core, together with an offline Python commitment protocol for prospective blind benchmarks. Published by the Recognition Physics Institute.

## Verification summary

Every module in this repository is checked by Lean 4 (`v4.27.0-rc1`) against Mathlib (`d7ea5678e6d426e87e9b4a65a48143c4874dc501`):

- **Every-declaration axiom check:** 3,349 constants across 47 library modules (2,281 theorems), all resting strictly within Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero custom axioms:** the library declares no `axiom` of its own.
- **Zero unfinished proofs:** no `sorry`, no `admit`, and no compiler-trusting `native_decide` anywhere in the codebase.
- **Headline audit:** 344 named theorems and certificates are individually audited by `RecognitionPhysics/Audit.lean` and matched by exact equality against `audit/manifest.json`.

## Contents

### 1. Core forcing chain and 8-point wave algebra

| Area | Modules | What is proved |
| --- | --- | --- |
| Unique mismatch cost `J` | `RecognitionPhysics/Cost/{Jcost,DAlembert,Classification,FunctionalEquation,Uniqueness}.lean` | `jcost_characterization` and `composition_logCurvature_forces_jcost`: the composition law together with unit log curvature uniquely characterizes `J(x) = (x + 1/x)/2 - 1` on positive reals, with no hidden typeclass or hypothesis stubs. |
| Unique golden ratio `φ` | `RecognitionPhysics/Forcing/GoldenRatio.lean` | `existsUnique_golden_ratio` and `self_similar_ratio_eq_phi`: an additively closed positive geometric scale sequence (`1 + r = r^2`) forces `r = φ = (1 + √5)/2`. |
| Minimal eight-step Gray cycle | `RecognitionPhysics/Forcing/EightTick.lean` | `eight_is_minimal_gray_period` and `grayCover_eight_tick_min`: any closed single-bit walk visiting all 3-bit patterns has period at least 8, and period 8 is attained explicitly (`grayCycle3`). |
| Three dimensions from linking | `RecognitionPhysics/Forcing/ThreeDimensions.lean` and `ThreeDimensions/**` | `linking_iff_three` and `existsUnique_linking_dimension`: some embedded circle in the `D`-sphere has a complement with nonzero first singular homology over `ℤ` if and only if `D = 3`. Includes an unconditional computation of `H₁(S¹; ℤ) ≅ ℤ` (`CircleHomology.circle_H1_iso_int`) directly on Mathlib's singular homology functor. |
| 8-point discrete Fourier algebra | `RecognitionPhysics/Spectral/DFT8.lean` | Pure linear algebra on `Fin 8 → ℂ`: unitarity (`dft8_unitary`), diagonalization of the cyclic shift (`dft8_diagonalizes_shift`), one-dimensional shift eigenspaces (`shift_eigenvector_unique`), and the 7-dimensional zero-sum subspace (`neutralSubspace_eq_span`, `finrank_neutralSubspace`). |

### 2. Fundamental physics

| Area | Modules | What is proved and exact premises |
| --- | --- | --- |
| Lattice electromagnetism | `RecognitionPhysics/Physics/Electromagnetism/{SpacetimeLattice,HomogeneousMaxwell,ChargeCurrent,InhomogeneousMaxwell,MaxwellDEC}.lean` | Gauge invariance of the lattice field strength (`fieldStrength_gauge_invariant`), the discrete Bianchi identity (`dF_zero`), homogeneous and inhomogeneous Maxwell equations on `ℤ⁴`, discrete continuity (`em_current_is_conserved`) for the current defined as the field divergence, and pointwise nonnegativity of the 4D two-form Hodge energy directly from the supplied positive-semidefinite (nonnegative) Hodge condition `star2_psd` (`energy2_nonneg_pointwise`). |
| Vacuum Einstein gravity | `RecognitionPhysics/Physics/Gravity/{Calculus4D,MatrixCalculus,Geometry,Palatini,EinsteinHilbert}.lean` | Smooth-variation derivation of the vacuum Einstein equations on `ℝ⁴` in any signature, with no global integrability assumption on the metric: proves Jacobi's determinant formula (`hasDerivAt_det`), volume-density and inverse-metric calculus, Levi-Civita metric compatibility (`metric_compat_cov`, `metric_compat_contra`), Ricci symmetry (`ricci_symm`), the Palatini identity (`palatini_identity`), contracted Palatini equals Voss-Weyl divergence (`contracted_palatini_eq_div`), vanishing of the 4D compactly supported divergence (`integral_partialDeriv_eq_zero_infty`), the Einstein-Hilbert first variation formula (`einstein_hilbert_first_variation`), and the exact equivalences `IsStationaryEH g ↔ ∀ x μ ν, einstein g x μ ν = 0` (`stationary_iff_einstein_zero`) and `IsStationaryEH g ↔ ∀ x μ ν, ricci g x μ ν = 0` (`stationary_iff_ricci_zero`) using smooth (`C^∞`) compactly supported variations and bump functions. Includes explicit Lorentzian witnesses: stationary flat Minkowski space (`minkowski_stationary`) and a smooth curved Lorentzian metric `diag(-1, 1, 1, 1 + x₀²)` proved nonstationary (`curvedLorentzian_not_stationary`). |
| Law of motion | `RecognitionPhysics/Physics/Motion.lean` | Symmetry of the 24-bond quaternion law under unit left and right bond permutations (`law4_sym`, `law4_refl`) and uniqueness of hop-equivariant maps up to a single common real factor on the 24 bonds (`hop_unique`). |
| Born rule, calibration-free ledger forcing, premise independence, and J-cost Gibbs bridge | `RecognitionPhysics/Physics/{BornRule,BornRuleForcing}.lean` | On eight complex modes: (1) `BornRule.lean` proves `modeLocal_born_unique` (mode-locality, normalization, and two-branch `cos² θ` calibration force the Born sector measure) and `mode_locality_load_bearing` (an explicit contextual fourth-power hybrid satisfying normalization, phase invariance, disjoint additivity, and two-branch calibration that disagrees with Born at `(1/2, 1/4, 1/4)`: `2/3` vs `1/2`). (2) `BornRuleForcing.lean` proves a genuinely calibration-free uniqueness theorem (`born_rule_from_ledger_primitives`, `two_register_born_from_ledger_primitives`) from five elementary laws (register-local modulus response with one shared `g`, sector additivity, total normalization, null-register silence, and singleton nonnegativity) via continuity-free scalar rigidity on `[0, 1]` (`unitInterval_additive_nonneg_identity`, `register_response_forced_square`), and proves every one of the five premises strictly load-bearing via five countermodels (four explicit closed-form constructions and one via a `ℚ`-linear functional obtained by extension: `register_locality_load_bearing`, `ledger_read_load_bearing`, `normalization_load_bearing`, `null_register_silence_load_bearing`, and `nonnegativity_load_bearing`). (3) Separately, for the explicit rate profile `recognitionProfile` defined so that `Jcost (recognitionProfile ϑ) = 2 cot ϑ`, the same path-action integral evaluates both complementary two-branch Gibbs weights to `sin² θ` and `cos² θ` (`kernel_match_pointwise`, `measurement_bridge_C_eq_2A`, `weight_equals_born_sin`, `weight_equals_born_cos`, `gibbsCosProb_eq`), `gibbs_normalization_forces_exponent_two` shows `c = 2` is the unique real exponent whose complementary weights sum to `1`, and `modeLocal_born_unique_from_jcost_gibbs` restates the two-branch calibration hypothesis of `BornRule.modeLocal_born_unique` as agreement of `μ` with `gibbsCosProb` (that identification remains an explicit hypothesis). (4) Proves DFT-8 Parseval preservation (`dft8_preserves_norm_sq`, `dft8_preserves_normalized`). Public literature: [Binary Marginal Invariance and the Quadratic Probability Rule in a Cost-Motivated Scalar Amplitude Model](https://recognitionphysics.org/publications/binary-marginal-invariance/BinaryMarginalInvarianceQuadraticRule.pdf) (accepted for publication in *Quantum Studies: Mathematics and Foundations*, Springer Nature, in production, 2026; link is the submitted manuscript), [The Five Postulates of Quantum Mechanics on the Record](https://recognitionphysics.org/publications/five-postulates/FivePostulates.pdf) (preprint, Zenodo `10.5281/zenodo.24246635`, Pith `10.67347/pith.preprint.2026.000075`, explainer at [recognitionphysics.org/anomalies/born-rule/](https://recognitionphysics.org/anomalies/born-rule/)), and [Record-Motivated Commutation Clauses, the Quantum Step, and the Square Rule in a Ledger Frame](https://recognitionphysics.org/publications/commutation-clauses-quantum-step/CommutationClausesQuantumStep.pdf) (preprint, Zenodo `10.5281/zenodo.24638481`). |
| Fine-structure numerical audit | `RecognitionPhysics/Physics/FineStructure.lean` | Exact numerical verification of the published v1.9.2 record ([FineStructureFromTheLedger-v1.9.2.pdf](https://recognitionphysics.org/publications/fine-structure-constant/FineStructureFromTheLedger-v1.9.2.pdf)): linear estimates (`137.0246` and `137.0193` within `0.00005`), propagated uncertainty bounds, and comparison to the reference value `137.035999177`. All published inputs, including the printed slope `0.0794553`, are stated explicitly; running and matching remain external. |
| Mass-table ratio algebra | `RecognitionPhysics/Physics/MassTable.lean` | Algebraic derivation of fermion mass ratios from the published rung table (`mass_ratio_from_rung_difference`, `general_anchor_ratio`, `same_Z_ratio`), cancellation of the charge-index gap within a charge sector, lepton ratio residuals against tabulated PDG values, and electroweak `W/Z` ratio and `Z` mass bounds. Published rungs and gap formulas enter as explicit inputs. |
| Standalone physics results | `RecognitionPhysics/Physics/Standalone.lean` | Four self-contained proofs: (1) Mellin thermal ratio `7/8` (`fermi_bose_ratio`); (2) Standard Model relativistic degrees of freedom `g_* = 28 + (7/8) * 90 = 106.75` (`g_star_derived_eq_decimal`) for the stated relativistic species counts; (3) cosmological amplitude band `0.015 < J(φ)/φ⁴ < 0.018` (`predictedPresentAmplitude_band`); and (4) geometric depth entropy `n (φ + 2) log φ` nats for `n` independent depths (`finDepthEntropy_eq_mul`, `forcedEntropy_eq`). |

### 3. Physical bond-ledger ethics core

- `RecognitionPhysics/Ethics/Core.lean`: Formalizes a physical bond ledger where each bond carries a positive multiplier and mismatch cost `J(x)`. Proves zero cost and zero skew characterize balance (`cost_eq_zero_iff_balanced`, `skewAbs_eq_zero_iff_balanced`), antisymmetry of pair skew (`pairSkew_antisymm`), unique geometric-mean repair conserving total log-flow while strictly lowering cost for an agent incident to both distinct repaired bonds with unequal multipliers and leaving agents incident to neither unchanged (`geom_mean_unique_min_of_product`, `equilibratePair_no_third_party_harm`, `equilibratePair_lowers_participant_cost`), nonnegativity of harm from a balanced baseline (`harm_nonneg`), and negative harm during off-balance repair (`exists_negative_harm_off_balance`). Also proves the logical independence of nonworsening (`ledgerConsent_iff_harm_nonpos`) and authorship from the public [Moral Code specification](https://github.com/jonwashburn/moral-code/blob/main/spec/SPEC.md) (`nonworsening_without_authorship`, `authorship_without_nonworsening`).

### 4. Prospective blind benchmark protocol

- `benchmarks/README.md` and `benchmarks/verify_commitment.py`: Offline, zero-dependency SHA-256 commitment and verification protocol for prospective blind evaluations across three prospective benchmark tracks (detailed in [benchmarks/README.md](benchmarks/README.md)), designed for public anchoring in [ni](https://distinction.one/ni/) alongside independent external timestamps so prospective accuracy can be audited without exposing private engine code.

## How to verify locally

Install Lean 4 via `elan` (matching `lean-toolchain`), then run:

```sh
# 1. Source structure, import allowlist, and hygiene check (no Lean build required)
python3 scripts/airlock_lint.py
python3 scripts/airlock_lint.py --selftest

# 2. Fetch prebuilt Mathlib cache and build all 47 modules plus the audit module
lake exe cache get
lake build

# 3. Run the every-declaration and headline axiom audit against audit/manifest.json
python3 scripts/audit_axioms.py
python3 scripts/audit_axioms.py --selftest

# 4. Run the blind benchmark commitment verifier self-test
python3 benchmarks/verify_commitment.py self-test
```

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
