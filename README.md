# Recognition Physics

Machine-verified Lean 4 proofs of the Recognition Physics forcing chain, 8-point discrete Fourier wave algebra, fundamental physics modules, and physical bond-ledger ethics core, together with an offline Python commitment protocol for prospective blind benchmarks. Published by the Recognition Physics Institute.

[What an exchange history determines](#what-an-exchange-history-determines) gives written proofs about local order, closed walks and the information in a spectrum. The corresponding [Lean proofs](RecognitionPhysics/Exchange) are included in the audit.

## Verification summary

Every module in this repository is checked by Lean 4 (`v4.27.0-rc1`) against Mathlib (`d7ea5678e6d426e87e9b4a65a48143c4874dc501`):

- **Every-declaration axiom check:** 123,045 constants across 1991 library modules (110,492 theorem entries, including generated declarations). All axiom dependencies belong to Lean's standard set (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero custom axioms:** the library declares no `axiom` of its own.
- **Zero unfinished proofs:** no `sorry`, no `admit`, and no compiler-trusting `native_decide` anywhere in the codebase.
- **Headline audit:** 2599 named theorems and certificates are individually audited by `RecognitionPhysics/Audit.lean` and matched by exact equality against `audit/manifest.json`.

## Where to start

Start with a question. Each answer links to the definitions and proofs
that give its assumptions and scope.

- [Cost and scale](#cost-and-scale)
- [Units and mass](#units-and-mass)
- [Couplings and neutrinos](#couplings-and-neutrinos)
- [Geometry and gravity](#geometry-and-gravity)
- [Quantum states and fields](#quantum-states-and-fields)
- [Recovering quantum information](#recovering-quantum-information)
- [Histories and participation](#histories-and-participation)
- [Estimates and limits](#estimates-and-limits)

### Cost and scale

**When does a comparison law force the canonical cost?**
Suppose *F* is continuous and strictly convex on positive ratios, agrees
at reciprocals, vanishes at 1 and has unit second derivative in log
coordinates at zero. At ratio 2 these conditions allow both 1/4 and 9/32.
What distinguishes the two costs?

Two positive ratios have the same cost exactly when they are equal
or reciprocal. To see why, suppose two distinct, nonreciprocal ratios
have equal cost. Taking reciprocals produces at least three distinct
ratios at that cost. Strict convexity puts the middle one below the
other two, a contradiction. The [proof](RecognitionPhysics/Derivation/Foundation/CostRepresentatives.lean)
also shows that the ledger can use any admissible cost with its states
and charge unchanged. The substitution rule follows from the description
of equal costs.

The [comparison ledger](RecognitionPhysics/Derivation/Foundation/LedgerCanonicality.lean)
allows substitution of equal costs in the expression *F*(*xy*) + *F*(*x/y*).
This gives a single function *P* of *u* = *F*(*x*) and *v* = *F*(*y*).
The [range proof](RecognitionPhysics/Derivation/Foundation/AttainedCosts.lean)
shows that every nonnegative cost occurs. The earlier
[all-real lifting argument](RecognitionPhysics/Derivation/Foundation/DAlembert/LedgerFactorization.lean)
also requires negative costs and therefore cannot apply here.

On the attained range the canonical formula *F*(*x*) = (*x* + 1/*x*)/2 − 1
is equivalent to two conditions. For every fixed *u*, *P* is affine in *v*,
and *P*(1,1) = 6. Here the two ones are costs. When the first condition
holds, symmetry and the value at zero force

> *P*(*u*,*v*) = 2*u* + 2*v* + (*P*(1,1) − 4)*uv*.

Both conditions matter. The cost *J*(*x*²)/4 is affine in this sense
and gives *P*(1,1) = 12. Another agrees with *J* up to cost 6
and gives *P*(1,1) = 6, but its law is nonlinear and its cost differs
from *J* at ratio 16. See `ledger_iff`, `diagonal_independent` and
`affinity_independent` in the range proof.

**What is the smallest value two equal costs can give?**
Fix any positive cost *u*. Suppose that with its first input fixed at
*u*, the comparison rule *P* sends the midpoint of any two nonnegative
costs to the midpoint of their outputs. Then

```
P(u,u) ≥ 4u + 2u².
```

[Equality at this one value of *u*](RecognitionPhysics/Derivation/Foundation/SharpDiagonal.lean#L180)
forces the canonical formula on every positive ratio, under the stated
cost assumptions. For *u* = 1 the lower bound is six. A measurement of
*P*(1,1) alone would leave the midpoint condition untested.

Here is why a single row can suffice. Nonnegative output makes the row
affine. Its slope has the form 2(1 + *cu*), with the same *c* at every
power of a ratio with cost *u*. Convexity in the ratio and unit curvature
at balance force *c* ≥ 1. At equality write *H*(*t*) = 1 + *J*(exp *t*).
For a fixed positive *a* with *J*(exp *a*) = *u*, we have

```
H(a+t) + H(a−t) = 2 H(a) H(t)
```

for every real *t*. At the growing centers *na*, the same convexity
and curvature bound the slopes of the secants from the left.
[The ratio (1 + *J*(*x*))/*x*](RecognitionPhysics/Derivation/Foundation/OneRow.lean)
then tends to a positive limit. Dividing by exp(*na*) and taking that
limit gives *H*(*t*) = cosh *t*.

A [second proof](RecognitionPhysics/Derivation/Foundation/MidpointCosts.lean)
uses two steps with irrational ratio. Any error at their sum would
persist at integer combinations arbitrarily near zero. The
[two-step recurrence](RecognitionPhysics/Derivation/Foundation/TwoShifts.lean)
works for general continuous functions with the stated normalization
and coefficient bounds.

When the six [comparison laws](RecognitionPhysics/Derivation/Foundation/LogicComposition.lean)
already apply, the rule is affine on each row. One equality
*F*(*x*²) = 4*F*(*x*) + 2*F*(*x*)² at a positive ratio with nonzero
cost then selects the canonical composition law. With unit curvature,
this gives the canonical cost. The six laws and curvature alone also
allow [a different coefficient](RecognitionPhysics/Derivation/Foundation/LogicComposition.lean#L176).
In that example *P*(1,1) = 12 and *F*(2) = 9/32, while the canonical
cost gives 1/4 at the same ratio.

A strict minimum at balance need not give a gap. For a set of positive
ratios containing 1, the other costs have a uniform positive lower
bound [exactly when 1 is isolated](RecognitionPhysics/Derivation/Foundation/BalanceGap.lean#L65).
This can happen even with a continuum of alternatives. For the set
{1} ∪ [2,∞), the least positive cost is 1/4.

Now require the set to contain another ratio and to be closed under
division. A gap exists [if and only if](RecognitionPhysics/Derivation/Foundation/RatioProgression.lean)
the ratios are the integer powers of a unique *b* > 1. The first step
*b* gives the smallest positive cost, (*b* − 1)²/(2*b*).
Without a gap, the ratios meet every open interval of positive length
in the positive reals. In particular, the [golden step and a rational ratio](RecognitionPhysics/Derivation/Foundation/GoldenAndRational.lean)
other than 1 in the same family force this second case. Taking the
golden step from an orbit uses the additive reading, positivity and
initial costly join assumptions of the scaling theorem.

**Which comparisons force the golden ratio along a sequence of states?**
Let each state have a positive reading. Compare any positive number of
copies of one reading with any positive number of the next. Advance both
states one step. Suppose a strict inequality may become a tie but can
never reverse. If the third reading is the sum of the first two, then
every step multiplies the reading by φ. The [converse also holds](RecognitionPhysics/Derivation/Foundation/OrbitComparisons.lean).
A change of ratio would put a rational number between the two ratios.
Its numerator and denominator supply a comparison that reverses.

There is a problem with a different argument in
[HierarchyRealization](RecognitionPhysics/Derivation/Foundation/HierarchyRealization.lean).
The auxiliary lemma `no_moduli_forces_uniform_ratios` assumes that
every positive real occurs as a reading. Choosing one state for each
reading exp(*t*) would inject the reals into a countable set of states.
The lemma is therefore vacuous, as `no_universal_lift` proves. The
comparison criterion above uses only states visited along the sequence.
The powers of φ realize its hypotheses on the natural numbers.

Even a system that admits every positive rational reading can fail the
comparison test. Add one at each step, starting at 1. The first three
readings satisfy 1 + 2 = 3. Yet four copies of 2 beat seven copies of
1, while four copies of 3 fall short of seven copies of 2.

**Can count readings determine the cost of an irrational ratio?**
At every ratio of two positive counts, suppose the report *F* agrees
with *gJ* to within ε for one gain *g* = 2/κ, with κ positive. Suppose
also that *F* has an upper bound near one and that for positive *x*, *y*

    F(√(xy)) ≤ (F(x) + F(y))/2 + δ.

For nonnegative ε and δ, the [error at every positive ratio](RecognitionPhysics/Derivation/Foundation/MidpointCalibration.lean)
is at most ε + 2δ. This bound is [sharp for real reports](RecognitionPhysics/Derivation/Foundation/SharpMidpointError.lean),
which may take negative values. With zero errors these conditions fix
the cost exactly. [Dropping either condition](RecognitionPhysics/Derivation/Foundation/MidpointCounterexamples.lean)
allows even a nonnegative report to pass every count comparison and
disagree elsewhere.

If the calibration can vary in [*L*, *U*] with 0 < *L* ≤ *U*, every
permitted reading of a [golden join](RecognitionPhysics/Derivation/Foundation/MidpointGoldenVisibility.lean)
exceeds ε exactly when *U*(ε + δ) < φ − 3/2. The converse that infers
golden scaling from a reading still requires exact addition of levels
and comparisons against every reference.

**Does one-step golden gain fix later growth?**
Take a complex 2 × 2 matrix *A*. Let *p* be the mean squared output
on the two coordinate vectors, minus one. A unit input attains squared
gain *y* [exactly when](RecognitionPhysics/Derivation/Exchange/GainInterval.lean#L133)

    y² − 2(p + 1)y + |det A|² ≤ 0.

The shear (*x*, *y*) ↦ (*x* + *y*, *y*) and the stretch
(*x*, *y*) ↦ (φ*x*, *y*/φ) both have price 1/2 and
[the same interval of squared gains](RecognitionPhysics/Derivation/Exchange/GainInterval.lean#L286)
from φ⁻² to φ². For the shear the two-step maximum
[is 3 + √8, below φ⁴](RecognitionPhysics/Derivation/Exchange/GainInterval.lean#L314). It [falls short at every power from two on](RecognitionPhysics/Derivation/Exchange/GainInterval.lean#L324).
For the stretch, [one fixed input attains φ²ⁿ](RecognitionPhysics/Derivation/Exchange/GainInterval.lean#L344)
at every step *n*. The golden scaling theorem fixes a ratio of readings.
[Identifying it with amplitude gain](RecognitionPhysics/Derivation/Exchange/GainInterval.lean#L362)
requires a physical reason for that choice.

**How much arithmetic follows from a succession of distinctions?** The [inductive construction](RecognitionPhysics/Derivation/Foundation/PrimitiveRecognitionCalculus/Orbit.lean) is equivalent to the natural numbers. An observation can still identify different steps. The [subfield generated by countably many real constants](RecognitionPhysics/Derivation/Foundation/PrimitiveRecognitionCalculus/GenerableReal.lean#L33) misses values represented by unrestricted sequences. In a countable first-order language, [a countable model can satisfy the same sentences](RecognitionPhysics/Derivation/Foundation/PrimitiveRecognitionCalculus/PRCModelTheoryNonForcing.lean) as the real structure. For a positive hierarchy, a common ratio above one and an additive third level [give φ](RecognitionPhysics/Derivation/Foundation/HierarchyForcing.lean). A [counterexample](RecognitionPhysics/Derivation/Foundation/HierarchyRealizationObstruction.lean) shows which conditions the weaker framework fails to supply.

**Why this scale and this cost?** [Golden scaling](RecognitionPhysics/Foundation/GoldenScaling.lean) starts from an additive reading, preservation of positive comparisons and an initial costly join. It derives the common ratio and the additive relation that fix it. [Native reporting](RecognitionPhysics/Foundation/NativeReporting.lean) starts with a function whose values agree with the specified apparatus on ratios of positive integers. With continuity on the positive axis and the unit calibration, the function must equal `Jcost`. The final theorem explains why the continuity premise matters. Changing the value at one positive irrational leaves all the literal reports intact.

**Which assumption fixes a cost?** On positive arguments the [composition law and unit logarithmic curvature](RecognitionPhysics/Derivation/Cost/FunctionalEquationStrict.lean) determine the function. Both hypotheses matter. Given a fixed sum of logarithmic changes, [equal steps minimize the total cost](RecognitionPhysics/Derivation/Cost/JensenSplit.lean). In the [weighted model](RecognitionPhysics/Derivation/Cost/Ndim/Hessian.lean), the second derivative along a direction is the hyperbolic cosine of the weighted coordinate times the square of its directional change. Directions orthogonal to the weights contribute zero.

**When do count reports determine the whole curve?** A comparison of
two positive counts gives a rational ratio. Suppose the report *F* at
every such ratio is exactly 2*J*/κ with the same κ > 0. For the
[formula to extend to every positive real](RecognitionPhysics/Derivation/Foundation/LiteralCalibration.lean),
it is necessary and sufficient that in every neighborhood of each ratio
there are count reports at or below its value and at or above it.
Equivalently, *F* decreases up to one and increases from one, allowing
ties. One reading then fixes the scale, since *F*(*x*) = 4*F*(2)*J*(*x*).

Allow raw additive error up to ε ≥ 0 at every count pair, with calibration
between *L* and *U*, where 0 < *L* ≤ *U*. Retain the neighborhood
condition. If calibration may vary, the
[exact band](RecognitionPhysics/Derivation/Foundation/CalibrationBand.lean)
is 2*J*(*x*)/*U* − ε ≤ *F*(*x*) ≤ 2*J*(*x*)/*L* + ε for all *x* > 0.
[One calibration for all readings](RecognitionPhysics/Derivation/Foundation/SharedCalibration.lean)
requires the band and one additional inequality for every positive *x*, *y*.

(*F*(*x*) − ε)*J*(*y*) ≤ (*F*(*y*) + ε)*J*(*x*).

These conditions suffice. Even a continuous ordered report unchanged by
reciprocation can [fail that inequality at 4 and 2](RecognitionPhysics/Derivation/Foundation/GainCounterexample.lean)
while meeting the band everywhere.

**How large a reading forces golden scaling?** Retain unrestricted
reference comparisons and an exact level-two sum of two earlier terms,
allowing a term to repeat. If the
reported cost of this join is strictly above ε, the multiplier must be φ.
[No lower threshold gives that guarantee](RecognitionPhysics/Derivation/Foundation/GoldenThresholdCounterexample.lean).
The neighborhood condition is unnecessary for this direction. With that
condition, every allowed report detects a true golden join above ε
[exactly when *U* ε < φ − 3/2](RecognitionPhysics/Derivation/Foundation/GoldenVisibility.lean).
Equality permits a miss. Without the condition, even exact count readings
can [miss the join](RecognitionPhysics/Derivation/Foundation/UnseenGoldenJoin.lean).
The error allowance concerns the report alone.

**How many comparisons force a common scale?** Take positive readings
and choose one reference e. Compare m copies of any state x with n copies
of e, for all positive integers m and n. Suppose a strict inequality can
become a tie after one update but can never reverse. If the ratio of x to
e changed, a rational n/m strictly between the old and new ratios would
reveal a reversal. So every reading changes by the
[same factor](RecognitionPhysics/Foundation/ObservableComparisons.lean).

* To force φ, the proof also uses a sum of two earlier levels at step two,
  positive reported cost for their ratio, and the specified reports on
  positive integer populations. Equal populations have zero cost.
  The summands must therefore be distinct levels. The factor ρ satisfies
  ρ² = ρ + 1. This argument needs no continuity.
* [A finite limit changes the result](RecognitionPhysics/Foundation/ComparisonResolution.lean).
  Test every pair with counts through N > 0. For a state no larger than
  the reference both before and after the update, the ratio changes by
  at most 1/N. For every positive N a system can pass all tests through N
  and reverse a comparison at N + 1, even with an entire orbit of powers of φ.
* [What the meter uses](RecognitionPhysics/Foundation/OppositeResiduals.lean)
  can be stated independently of φ. Assume a complex amplitude space with
  energy positive on nonzero vectors and scaling by the squared modulus.
  At equal unit amplitudes and positive calibration, positive reference
  contrast together with zero reading is equivalent to two nonzero
  opposite residuals. Their common magnitude cancels in the normalized
  reading. Extending the population reports to all positive real ratios
  requires a further condition such as continuity.

**What can a cycle tell us?** A [reflected Gray cycle](RecognitionPhysics/Derivation/Patterns/GrayCycleBRGC.lean) visits every binary pattern with one bit changing per step. The [dimension test](RecognitionPhysics/Derivation/Foundation/DimensionForcing.lean) separates the condition of having eight binary configurations from the topological test of linking. The shift on eight coordinates has a full [eigenbasis over the complex numbers](RecognitionPhysics/Derivation/Foundation/ComplexStructureForcing.lean) and no such basis over the reals.

### Units and mass

**Can a calibration match any two targets and still miss the third?**
Fix the conversion to the speed of light. Divide the converted reduced
action and gravitational constant by their reference values to obtain
*x* and *y*. Divide seconds per tick by the nominal tick to obtain *t*.
The nominal tick is calculated from those same reference values.

The [possible positive triples](RecognitionPhysics/Derivation/Constants/AnchorCoordinates.lean)
are exactly those with *xy* = *t*²/(4π log 2), using the natural logarithm.
Any two ratios can equal one. All three cannot. If we minimize the
largest of the three absolute deviations from one, the
[smallest tolerance](RecognitionPhysics/Derivation/Constants/ThreeAnchorMinimum.lean)
lies strictly between 49.383% and 49.385%. At that unique calibration
the first two ratios fall short by the same fraction that the third
exceeds one. This compares the specified formulas and targets. It gives
no estimate of experimental error.

More generally, a finite table of positive interval constraints of the
[stated dimensional form](RecognitionPhysics/Derivation/Constants/CalibrationTriples.lean)
fits one calibration exactly when every group of at most three rows
fits. The example above shows why pairs can miss a conflict.
[Endpoint comparisons](RecognitionPhysics/Derivation/Constants/CalibrationIdentificationTest.lean)
also decide whether the calibration is unique.

**When does cost balance determine the length in the gravity formula?**
Curvature cost 2*u*² equals a positive reference cost *b* at just one
positive length, √(*b*/2). With *b* = 1 this gives 1/√2. The
[native length](RecognitionPhysics/Derivation/Constants/RecognitionCostRoots.lean)
used in the gravity formula is 1. At balance the stated total cost is
2, and halving the length reduces it to 5/4.

Let *L* and *M* be additive readings on the same group of signed
quantities. Suppose *L*(*e*) is the positive balance length and, for
every *x*, the statements *L*(*x*) > *L*(*e*) and *M*(*x*) > 1
have the same truth value. Then [every such reading](RecognitionPhysics/Derivation/Constants/RecognitionThresholdCuts.lean)
has the form *M* = *L*/*s*, with *L*(*e*) ≤ *s* < *L*(*e*) + *L*(*z*)
for **every** positive increment *L*(*z*).

This condition [forces the native gravity coefficient](RecognitionPhysics/Derivation/Constants/RecognitionThresholdUniqueness.lean)
exactly when *L* has arbitrarily small positive increments.
For *b* = 1 on the real line, with *L*(*x*) = *x*, it forces
*M*(*x*) = √2 *x*. For [integer counts of the balanced step](RecognitionPhysics/Derivation/Constants/RecognitionThresholdExamples.lean),
the possible coefficients *g* range over **G/4 < *g* ≤ G** with
the native action and speed fixed. Each reading has its own calibration
for the supplied action and gravity targets. [None also fits the nominal time](RecognitionPhysics/Derivation/Constants/RecognitionThresholdCalibration.lean).
The physical questions are whether both readings have this additive
structure and agree on the threshold for every signed quantity.

**Which physical constants follow from a choice of units?** In the [unit convention](RecognitionPhysics/Derivation/Constants.lean) the tick, length step and speed are one. The definitions of the action and gravitational scale give `κ ℏ = 2π / log 2`. The [decimal reference values](RecognitionPhysics/Derivation/Constants/ExternalAnchors.lean) enter separately. The [selection criterion](RecognitionPhysics/Derivation/ConstantsOfNature/ParameterTarget.lean) asks whether every admitted world gives the same table of parameters, assuming at least one such world exists. The [exponential](RecognitionPhysics/Derivation/Constants/Alpha.lean) and [additive](RecognitionPhysics/Derivation/Constants/AlphaDerivation.lean) formulas for the inverse coupling are distinct models. The proofs specify their inputs and establish their algebra.

**What can two readings determine?** With the speed of light fixed, two
unit readings determine the time and energy scales exactly when the
[two dimension rows are independent](RecognitionPhysics/Derivation/Constants/AnchorIndependence.lean).
Time and length alone fail this test. Action and gravitation pass it. If
their absolute changes on a logarithmic scale are at most ε and η, the
[largest possible change in log time](RecognitionPhysics/Derivation/Constants/AnchorUncertainty.lean)
is (ε + η)/2. The proof gives a pair of readings that attains the bound.
The values used for calibration are inputs.

[Agreement between displays](RecognitionPhysics/Derivation/Constants/DisplayAgreement.lean)
has a different consequence. Two readings can agree to any positive
tolerance while both miss the target by arbitrarily much. An independent
absolute bound on either reading controls the error in the other.

**Which dimensions can these units express?** Integer powers of speed,
action and the gravitational constant give exactly the dimensions for
which the sum of the length, time and mass exponents is even. The
[parity calculation](RecognitionPhysics/Derivation/Constants/DimensionLattice.lean)
also explains when a square root supplies the missing dimension.
Matching three given positive values determines
[one positive set of scales](RecognitionPhysics/Derivation/Constants/ScaleReconstruction.lean).
For the supplied reference values of *c*, ℏ and *G*, the time scale is
the Planck time, strictly longer than the separately defined canonical tick.
The [normalization calculation](RecognitionPhysics/Derivation/Constants/NormalizationCalibration.lean)
makes the extra factor of π explicit.

**When can a change of units explain a discrepancy?** For positive
values of speed *c*, action ℏ, gravity *G* and mass *m*, one common
change of length, time and mass units can convert one table to another
if and only if the [two ratios *Gm*²/(ℏ*c*) agree](RecognitionPhysics/Derivation/Constants/GravitationalRatio.lean).
Under a convention that fixes speed, the speed entries must also agree.
Which physical mass to use remains an input.

For a finite table with integer dimensions, there is always a
[finite list of invariant products](RecognitionPhysics/Derivation/Constants/UnitEquivalence.lean)
that settles the same question. The powers in each product cancel the
unit changes. For [signed readings](RecognitionPhysics/Derivation/Constants/UnitSign.lean),
zeros and signs must agree first. The products then test only the nonzero
entries. A conversion can exist even when the
[unit scales are not unique](RecognitionPhysics/Derivation/Constants/UnitRecovery.lean).

Suppose each log reading differs from a known log baseline by an integer
linear combination of real parameters and log unit scales. A product that
cancels the units and every parameter except one determines that parameter.
If there is no such product and all parameter values are allowed, the
[chosen coordinate can take any real value](RecognitionPhysics/Derivation/Constants/ParameterIdentifiability.lean)
at each fit, as other parameters and units adjust. The
[finite tests](RecognitionPhysics/Derivation/Constants/FiniteParameterTests.lean)
separate existence of a fit from uniqueness. Applying them to
[a physical family](RecognitionPhysics/Derivation/Constants/PhysicalTableSelection.lean)
requires the stated response law, baseline and admissible worlds.

**Can gravity, reduced action and the assigned electron mass share a
calibration?** [The units cancel](RecognitionPhysics/Derivation/Constants/ElectronGravityInvariant.lean)
in Gm²/(ℏc). With the native definitions and m = E φ², this gives
φ⁴/(4 log 2), between 2.47209 and 2.47210. The value from the
[supplied inputs](RecognitionPhysics/Derivation/Constants/ExternalAnchors.lean)
lies between 1.7516 × 10⁻⁴⁵ and 1.7520 × 10⁻⁴⁵. This comparison allows
G to vary by three listed uncertainty units, fixes the electron mass
at the listed value and varies reduced action from its rounded value
through h/(2π). It excludes this simultaneous interpretation. Assigning
a real number to a mass level leaves its physical identification open.

* [Fitting action and gravity](RecognitionPhysics/Derivation/Constants/NativeScaleCompatibility.lean)
  at their central values fixes the scales. The resulting
  [mass](RecognitionPhysics/Derivation/Constants/ElectronScaleTest.lean)
  is between 3.7565 × 10²² and 3.7566 × 10²² times the reference.
  [Changing units](RecognitionPhysics/Derivation/Constants/ElectronUnitConventions.lean)
  consistently leaves the dimensionless test unchanged.
* [All integer exponents](RecognitionPhysics/Derivation/Constants/ElectronRungExclusion.lean)
  in m = E φʳ fail the same test. The closest coupling occurs at
  r = −106 and exceeds the reference by 1.90% to 1.94%. In a separate
  [mass ratio test](RecognitionPhysics/Derivation/Constants/MassLadderResiduals.lean),
  the nearest integer powers of φ miss the proton to electron and
  electron to muon ratios by about 20.20% and 3.90%, respectively.
* [The exponential formula](RecognitionPhysics/Derivation/Constants/AlphaInputIntervals.lean)
  for the inverse fine-structure constant gives a value between
  137.0367660070 and 137.0367660072. The
  [two additive formulas](RecognitionPhysics/Derivation/Constants/AlphaFormulaResiduals.lean)
  apply the same correction with opposite signs. Both give values below
  the supplied 137.035999177. With an unrestricted tail,
  [the series can reach any target](RecognitionPhysics/Derivation/Constants/AlphaSeriesFreedom.lean)
  after any fixed finite prefix. A predictive series would need an
  independent rule for those terms.
* The [two-input fit](RecognitionPhysics/Derivation/Constants/FineStructureJointFit.lean)
  starts from the measured inverse coupling. It determines exactly which
  inputs bring both alternatives within one propagated width. Interpreting
  the widths statistically would require an additional error model.

**Can another reading of the length threshold change that result?**
Changing units leaves the coupling alone. Changing the length reading
itself can change the gravity coefficient. Write *G* for the native
coefficient and *w* for the length the proposed reading assigns to
the balanced step. The [coefficient in the new test](RecognitionPhysics/Derivation/Constants/ThresholdMassRatio.lean) is *w*²*G*.

At fixed speed, gravity and action references, a positive mass comparison
[fixes the reading and calibration](RecognitionPhysics/Derivation/Constants/ThresholdMassSelection.lean)
whenever a fit exists. One threshold condition decides existence.
Every additional mass must have the same ratio to its reference.
With [arbitrarily fine positive increments](RecognitionPhysics/Derivation/Constants/ThresholdMassSelection.lean)
the thresholds force *w*² = 1. With integer counts, any 1/4 < *w*² ≤ 1 is possible.

The distinction changes the [electron test](RecognitionPhysics/Derivation/Constants/ThresholdElectronTest.lean)
for *m* = *E* φʳ. With fine increments, every integer *r* fails.
With integer counts, exactly −106 and −105 admit fits at the rounded
central references. The same two exponents are possible in the wider
comparison interval. At the central references each fixes a different
calibration, gravity coefficient and tick. Choosing a reading to fit the
target supplies no independent prediction. The assigned exponent 2
fails for every reading that agrees on the threshold.

**Do two supplied mass scales lie on the same ladder?** For a common nonzero scale and integer indices, a ratio of levels must be an integer power of φ. The [exact input ratio](RecognitionPhysics/Derivation/Constants/MassRungComparison.lean) 246000/0.511 lies strictly between φ²⁷ and φ²⁸. This excludes that exact assignment. Changing either input, the scale convention or the level rule changes the question.

**How closely can one scale fit three masses?** Give each mass the form
*s* φⁿ, with the same positive scale *s* and an arbitrary integer for
each particle. Use the [nominal inputs](RecognitionPhysics/Derivation/Constants/ExternalAnchors.lean)
for the electron mass *E*, the proton to electron ratio *P* and the
electron to muon ratio *R*. Compare the masses to *E*, *EP* and *E/R*.
The error for one prediction is its absolute difference from its target
divided by the target.

Even with this freedom, the smallest possible worst error is
[between 11.066002% and 11.066004%](RecognitionPhysics/Derivation/Constants/MassShape.lean).
At the [optimum](RecognitionPhysics/Derivation/Constants/MassScaleOptimum.lean),
the proton and muon exponents exceed the electron exponent by 16 and 11.
Put *A* = φ¹⁶/*P* and *B* = φ¹¹*R*. The predicted electron mass is
2*E*/(*A* + *B*). The proton excess and muon deficit are both
(*A* − *B*)/(*A* + *B*) as fractions of their respective targets.

Now require the native scale, the same conversion to kilograms, the
specified speed and the nominal decimals for ℏ and *G*. The
[minimum worst error](RecognitionPhysics/Derivation/Constants/MassFrontierBounds.lean)
rises to between 21.340% and 21.348%. Allowing the two latter inputs to
vary by a common fraction *d* [improves the fit](RecognitionPhysics/Derivation/Constants/MassFrontier.lean)
until *d* reaches a threshold between 8.824% and 8.831%.
Fixing the [electron exponent to 2](RecognitionPhysics/Derivation/Constants/ElectronRung.lean)
while requiring both nominal decimals puts the [smallest worst fractional error](RecognitionPhysics/Derivation/Constants/MassAssignmentNominal.lean)
between 3.75 × 10²² and 3.77 × 10²². These bounds test the single-power
identification under the stated conversions. They assign no measurement
uncertainties.

**Can a change of units reconcile the two Planck conventions?**
The library gives two constructions. One reconstructs Planck quantities
from reference inputs. The other specifies native length, time and mass
directly. Suppose we convert those three entries and ask for agreement
with the reconstruction, using the same calibration for reduced action
and gravity. The speed of light stays fixed.

[Matching the two anchors](RecognitionPhysics/Derivation/Constants/PlanckConflict.lean#L36)
gives a mass ratio of one. The length and time ratios both lie
[between 3.330 and 3.331](RecognitionPhysics/Derivation/Constants/PlanckConflict.lean#L31).
Even [independent positive changes of the three units](RecognitionPhysics/Derivation/Constants/PlanckUnitAudit.lean#L90)
cannot reconcile all five definitions.

Let *h* = φ⁻⁵ be the native reduced action. Minimize the largest absolute
departure of the five ratios from one. There is a
[unique optimum](RecognitionPhysics/Derivation/Constants/PlanckConflict.lean#L133).
The [smallest tolerance](RecognitionPhysics/Derivation/Constants/PlanckConflict.lean#L138)
is (1 − √*h*)/(1 + √*h*), strictly
[between 53.81% and 53.82%](RecognitionPhysics/Derivation/Constants/PlanckConflict.lean#L77).
This tests the proposed identification of two definitions. It gives no
estimate of disagreement with experiment.

**Why test the clock and the three masses together?**
Consider three requirements. Allow a relative error budget *d* for the
two anchors, ask for the optimal three-mass fit at that budget, and
require the tick ratio obtained when both anchors are exact.

For every positive *d* through the stated threshold,
[every pair is feasible](RecognitionPhysics/Derivation/Constants/MassClockConflict.lean#L76).
The three together are impossible. The first two already
[select one calibration](RecognitionPhysics/Derivation/Constants/MassClockConflict.lean#L45).
It multiplies the exact-anchor tick ratio by √(1 − *d*²).
An interval for the clock works
[exactly when it contains that value](RecognitionPhysics/Derivation/Constants/MassClockConflict.lean#L50).
At the threshold the required ratio lies
[between 2.939 and 2.941](RecognitionPhysics/Derivation/Constants/MassClockConflict.lean#L90).

### Couplings and neutrinos

**What can entropy per photon tell us about particle counts?**
In an ideal gas at temperature *T* > 0, the
[radiation integrals](RecognitionPhysics/Derivation/Cosmology/Radiation.lean)
give 2ζ(3)*T*³ and π⁴*T*⁴/15 for the second and third Bose moments.
Subtracting twice the Bose function at half the temperature gives the
Fermi function. For the energy integral that leaves 1 − 2/16 = 7/8.

The [two-temperature calculation](RecognitionPhysics/Derivation/Cosmology/Bath.lean)
uses the radial density factor 1/(2π²), zero chemical potential and
pressure equal to one third of the energy density. Start with two photon
degrees of freedom, four coupled fermion degrees and six decoupled
fermion degrees. Suppose the decoupled gas cools according to
*V*₀*T*₀³ = *V U*³, with positive volumes and temperatures. Here *U* is
its final temperature and *T* the final photon temperature. Conserving
entropy in the coupled gas as its fermions disappear is equivalent to
(*U*/*T*)³ = 4/11. Each condition gives total entropy per photon strictly
between 7.0393 and 7.0396.

Even the exact predicted entropy per photon leaves an ambiguity.
Under the cooling and entropy equations, the
[count theorem](RecognitionPhysics/Derivation/Cosmology/Degrees.lean)
gives all possible pairs of coupled and decoupled fermion counts.

> (4 + 22*k*, 6 + 21*k*) for any natural number *k*, including zero.

Every pair admits positive parameters in this model. An independent
cubed temperature ratio of 4/11 singles out (4, 6). The larger pairs
illustrate what the equations allow. Establishing the particle content
of nature needs independent evidence.

**What do the strong, gravity and thermal formulas have in common?**
With the stated numerical conventions, π times the proposed strong
coefficient equals twice the cost at φ, four times the square of the
unconverted recognition length, and 2(cosh(log φ) − 1).
The [identities and their converses](RecognitionPhysics/Derivation/Constants/GoldenCoefficientRelations.lean)
distinguish which quantities this determines. Fix the native speed,
action and bit normalization. In the gravity formula only one positive
length gives the required ratio. In the thermal formula, fixing the
energy conversion determines the product of the external coefficient
and the temperature scale. A comparison to a measured strong coupling
also requires a physical scale and a convention for the coupling.

**Can the same higher corrections give both inverse couplings?**
Take the seed *S* = 44π, the gap *g* = *w*₈ log φ and the first
correction δ = −103/(102π⁵). Write *R* for the sum of the corrections
from order two onward, whenever it exists.

* In the [precision hypothesis](RecognitionPhysics/Derivation/Constants/AlphaHigherOrder.lean),
  the series subtracts its own first correction before adding the terms.
  That first correction cancels. The limit is *S* + *R*.
* Starting with the [additive first-order formula](RecognitionPhysics/Derivation/Constants/AlphaFormulaResiduals.lean),
  the limit with the same later terms is *S* − *g* + δ + *R*.

The [difference](RecognitionPhysics/Derivation/Constants/AlphaSeriesLimits.lean)
is *g* − δ, even if the two sums stop a fixed number of terms apart.
Suppose the first series converges to 137.035999206 as specified in
the hypothesis. The [second limit](RecognitionPhysics/Derivation/Constants/AlphaPrecisionOffset.lean)
then lies strictly between **135.8342080189798 and 135.8342080189802**.
The reference value in this hypothesis differs from 137.035999177 used
in other comparisons here.

To reach the same target, the second series must increase the sum of
its later terms by *g* − δ, between 1.2017911870198 and 1.2017911870202.
That is also the [least total absolute change](RecognitionPhysics/Derivation/Constants/AlphaTailMinimum.lean).
The [coefficient construction](RecognitionPhysics/Derivation/Constants/AlphaCoefficientMinimum.lean)
attains it while leaving any prescribed finite prefix intact. Each
order *j* permits 102ʲ free entries. By choosing a sufficiently high
order one can spread the entire change among entries at that order,
making each change as small as desired. Predicting the coupling
requires a physical constraint on the coefficients and a choice of
which subtraction the series represents.

**When do five mixing readings fix three angles and a phase?**
Use the [specified entries](RecognitionPhysics/Derivation/ConstantsOfNature/MixingQuartet.lean)
with angles in [0, π/2] and phase in (−π, π]. Let *B*, *A*, *C*, *d*
be the squared magnitudes of entries *e3*, *e2*, *μ3*, *μ1*. The signed reading is

    j = Im(U[e,3] U[μ,1] conjugate(U[e,1] U[μ,3])).

These readings are unchanged by multiplying rows and columns by phases.

Write *h* = 1 − *B*. For 0 ≤ *B* < 1 and 0 ≤ *A*, *C* ≤ *h*, define

    P = B A (h − A) C (h − C)
    X = h²d − A(h − C) − (h − A)CB
    Y = 2hj.

The [test for a solution](RecognitionPhysics/Derivation/ConstantsOfNature/MixingDataTests.lean)
is *X*² + *Y*² = 4*P*. The solution is unique precisely when that
equation holds and *P* > 0. The [only other possible data](RecognitionPhysics/Derivation/ConstantsOfNature/MixingOuterFace.lean)
have *B* = 1, *A* = *C* = *j* = 0 and 0 ≤ *d* ≤ 1. In every feasible
case without uniqueness, every phase in the chosen interval is possible.

For [constructed readings](RecognitionPhysics/Derivation/ConstantsOfNature/MixingExamples.lean)
(1/4, 3/8, 3/8, 5/16), the only compatible values of *j* are ±3/32.
Each gives a distinct, unique phase. [Both choices](RecognitionPhysics/Derivation/ConstantsOfNature/MixingTableWitness.lean)
remain possible at the same mass readings when the blocks vary
independently. [Selecting the entire table](RecognitionPhysics/Derivation/ConstantsOfNature/MixingTableSelection.lean)
also needs the other blocks, including a choice of neutrino type and,
for Majorana neutrinos, the two additional phases. The entry formulas
and access to the readings are hypotheses.

**Can different angles and phases describe the same matrix?**
Take any two complex 3 × 3 matrices with orthonormal rows. Allow
independent changes of phase on each row and column, with labels fixed.
The [five readings above](RecognitionPhysics/Derivation/ConstantsOfNature/MixingCompletion.lean)
agree exactly when one matrix is obtained from the other this way.
Orthogonality determines the real part of the product whose imaginary
part is *j*. The proof includes zero entries.

[Every feasible reading has a matrix](RecognitionPhysics/Derivation/ConstantsOfNature/MixingRealization.lean).
Without the sign information in *j*, the possibilities are the class
of that matrix and the class of its complex conjugate. They coincide
exactly when *j* = 0, precisely the case admitting a real representative.
A physical interpretation that restricts column phases needs a separate
argument.

Even within one class the angle coordinates can vary. At *B* = 1 the
middle angle is π/2. Either outer angle can range over [0, π/2].
A [pair of angles](RecognitionPhysics/Derivation/ConstantsOfNature/MixingBranches.lean)
*x*, *z* works exactly when sin²(*x* − *z*) ≤ *d* ≤ sin²(*x* + *z*).
For *d* = 0 this forces *x* = *z*.

**What would determine the whole table of physical parameters?**
Consider [a table](RecognitionPhysics/Derivation/ConstantsOfNature/ParameterTarget.lean)
with 19 Standard Model entries, three squared neutrino masses, four
mixing entries and the neutrino type. Two further phase entries matter
only in the Majorana case. [Changing inactive slots](RecognitionPhysics/Derivation/ConstantsOfNature/ParameterObservables.lean)
leaves the readout unchanged. Active phases are compared as real numbers.

Suppose every combination of fitting blocks is allowed. The
[criterion for a unique table](RecognitionPhysics/Derivation/ConstantsOfNature/FullTableSelection.lean)
requires a fit. Under the stated response law, dimensionless products
must isolate each of the 19 coordinates. The mixing data must select one
solution and the type constraints one branch, with both phases specified
if that branch is Majorana.

For instance, signed mass gaps here compare squared masses. Adding one
to each squared mass preserves all those differences. One exact
[weighted sum](RecognitionPhysics/Derivation/ConstantsOfNature/JointEndpointRows.lean)
with nonzero total weight fixes the candidate shift. The shift must give
a nonnegative spectrum and satisfy every other row. Zero-total rows can
rule out a fit even though they cannot fix the shift.

[Several ambiguities can coexist](RecognitionPhysics/Derivation/ConstantsOfNature/FullTableWitnesses.lean).
If physical constraints tie the blocks together,
[compare the tables that actually occur](RecognitionPhysics/Derivation/ConstantsOfNature/FullTableComparison.lean).
Two distinct admitted tables with equal observations refute selection
from those observations. Two formal alternatives alone may fail that
test. The proofs take the response law and available readings as inputs.

**What determines the formula?** Among positive differentiable curves *g* on ℝ, the initial value *g*(0) = 44π and the constant [logarithmic derivative](RecognitionPhysics/Derivation/Constants/AlphaExponentialForm.lean#L77) −1/(44π) [uniquely determine](RecognitionPhysics/Derivation/Constants/AlphaGapUniqueness.lean#L7) *g*(*x*) = 44π exp(−*x*/(44π)). The [eight-point Fourier calculation](RecognitionPhysics/Derivation/Constants/GapWeight/ProjectionEquality.lean) recovers w for the specified pattern, weights and projection scale. The [three counting conditions](RecognitionPhysics/Derivation/Constants/AlphaGenesis/KappaGammaIrreducibility.lean) admit a positive multiplier for **every** positive target. A further condition must select a strength. The [criterion](RecognitionPhysics/Derivation/Constants/AlphaGenesis/AlphaIdentificationCriterion.lean) states which parameter pairs it must admit. Converting a cost to [joules](RecognitionPhysics/Derivation/Constants/EnergyCalibrationTarget.lean) likewise requires a calibration.

**How small must the higher corrections be?**
Fix every entry through order *n*. Write *P* for the resulting value
after subtraction. At order *n* + 1 + *k*, let each entry vary independently
between −*eₖ* and *eₖ*, with *eₖ* nonnegative. The total allowance is

    B = ∑ₖ 102ⁿ⁺¹⁺ᵏ eₖ,    k = 0, 1, 2, …

For finite *B* every completion converges, and [the possible limits](RecognitionPhysics/Derivation/Constants/CorrectionCapacity.lean#L49)
fill [*P* − *B*, *P* + *B*]. Reaching either endpoint requires
[every free entry](RecognitionPhysics/Derivation/Constants/CorrectionEnvelope.lean#L74)
to reach its bound on that side. If the sum diverges, finitely many
additional rows can attain any real target.

For *eₖ* = *c r*ᵏ with *c*, *r* ≥ 0, all targets are possible
[exactly when *c* > 0 and 102*r* ≥ 1](RecognitionPhysics/Derivation/Constants/GeometricCorrection.lean#L36).
For 102*r* < 1 the [least nonnegative *c*](RecognitionPhysics/Derivation/Constants/GeometricCorrection.lean#L60)
to reach *A* is |*A* − *P*| (1 − 102*r*) / 102ⁿ⁺¹.
With [zero allowance](RecognitionPhysics/Derivation/Constants/GeometricCorrection.lean#L69), only *P* is attainable.
The [two conventions](RecognitionPhysics/Derivation/Constants/InverseCouplingEnvelope.lean#L43)
give different *P* and hence different tests at the supplied precision
value. A prediction still needs an independent choice of subtraction
and a physical reason for the coefficient bounds.

**Can one series satisfy both readings?**
Fix the rows through order *n* ≥ 1, with the prescribed first sum δ.
Use the same later rows under both subtraction conventions. If the
precision limit is *x*, the spectral limit is *x* − *D*, where
[*D* = *g* − δ](RecognitionPhysics/Derivation/Constants/AlphaSeriesLimits.lean#L32). The targets *a* and *b* therefore ask for *x* near
*a* and near *b* + *D*.

When the independent bounds give finite allowance *B* about the precision
value *P*, [three intervals must intersect](RecognitionPhysics/Derivation/Constants/SharedCorrectionWindows.lean#L63).
The [smallest common tolerance](RecognitionPhysics/Derivation/Constants/SharedCorrectionWindows.lean#L108) is

    max( |D − (a − b)| / 2, |P − a| − B, |P − D − b| − B ).

One series attains it. Even with [unbounded total allowance](RecognitionPhysics/Derivation/Constants/SharedCorrectionWindows.lean#L79),
the separation still matters. For equal targets at least half of |*D*|
must fit inside the common tolerance.

**Does the exponential formula reproduce the two supplied inverse couplings?** It misses both. Set φ = (1 + √5)/2, w = (348 + 210√2 − (204 + 130√2)φ)/7 and A = 44π exp(−w log(φ)/(44π)). The [interval proof](RecognitionPhysics/Derivation/Constants/AlphaModelBounds.lean) gives **137.0367 < A < 137.0368**. Each reference decimal, [137.035999206](RecognitionPhysics/Derivation/Constants/AlphaHigherOrder.lean) and [137.035999177](RecognitionPhysics/Derivation/Constants/AlphaGenesis/AlphaCheckpointRateBandCoverageProbe.lean), lies more than 0.0007 below A. Lean compares the two supplied numbers with the expression. The data sources and experimental uncertainties require separate verification. The earlier linear calculation uses a reference value as an input.

**Can the proposed corrections predict the fine-structure constant?**
The inverse coupling supplied for comparison is A = 137.035999177,
with width σ = 0.000000021. The proofs compare values with the interval
from A − 3σ to A + 3σ. A width here is a numerical unit of comparison.

* The [loop expression](RecognitionPhysics/Derivation/Constants/LoopRateLaw.lean)
  increases strictly with nonnegative exit rate. [Matching A](RecognitionPhysics/Derivation/Constants/LoopRateCalibration.lean)
  fixes a unique rate between 0.879140439 and 0.879140440. Matching
  4πφ⁵ − 5 log φ calls for a different rate, between 0.838506815 and
  0.838506816. A prediction needs an independent way to fix the rate.
* A correction weighted by the twelve edges of a cube requires a
  [weight between 11.9274 and 11.9295](RecognitionPhysics/Derivation/Constants/SeamWeightIntervals.lean).
  Give an edge at depth d the weight φ⁻ᵈ and sum the twelve weights.
  [Among all nonnegative integer depths](RecognitionPhysics/Derivation/Constants/SeamDepthOptima.lean)
  the closest inverse occurs when all twelve depths are zero. It falls between 219.11
  and 219.13 widths below A. Requiring descent to a single seed as in
  `IsSeedDepth` puts even the best value more than 12,643 widths above A.
  The [walk and face prescriptions](RecognitionPhysics/Derivation/Constants/SeamGeometryComparisons.lean)
  miss by more.
* In a [separate expansion](RecognitionPhysics/Derivation/Constants/FiniteCorrectionFreedom.lean)
  order n has 102ⁿ real coefficients. Even an arbitrarily small positive uniform
  bound on each later coefficient allows any limit after a fixed finite
  prefix. What matters is the sum of the contributions.
* [Three atomic ratios](RecognitionPhysics/Derivation/Constants/AtomicRatioCalibration.lean)
  use the same α. In units of the electron rest energy, the Hartree
  and Rydberg energies are α² and α²/2. Their fractional errors coincide.
  The Bohr radius in reduced Compton wavelengths is 1/α.
* [Converting the electron mass](RecognitionPhysics/Derivation/Constants/MassMeasurementPaths.lean)
  between the listed kilogram and energy values preserves both integer
  mass exclusions. [Other exact coefficients](RecognitionPhysics/Derivation/Constants/NativeNumericalRelations.lean)
  include φ⁻³/π and 12π. Comparing the first with a physical strong
  coupling still requires a scale and a scheme.

**Can a correction recover the reference?** With a free real parameter, [any positive target can be fitted](RecognitionPhysics/Derivation/Constants/AlphaGenesis/SeamCandidateTest.lean). For the specific twelve-edge proposal, let t be the spectral load and take one step to be sinh(t) − t. The correction that would fit 137.035999177 lies [strictly between 11 and 12 steps](RecognitionPhysics/Derivation/Constants/AlphaGenesis/SeamGrammarVerdict.lean). Twelve steps give a value between 0.0000043 and 0.0000048 below the target, beyond the supplied window of 0.000000021. Even [assigning natural-number depths separately to the twelve edges](RecognitionPhysics/Derivation/Constants/AlphaGenesis/SeedDepthExclusion.lean) leaves an absolute discrepancy greater than 0.0000043 under the stated weighting rule.

**Can four comparisons use one pair of parameters?** For the
[three output formulas and four rows](RecognitionPhysics/Derivation/Constants/FourLoopRows.lean),
require every output to lie within the same multiple of its quoted
width in every row. The fourth row uses the supplied SMDR residuals
to reconstruct comparison values at the specified reference. The
[smallest possible multiple](RecognitionPhysics/Derivation/Constants/FourLoopStrength.lean)
is 2213/2215 when the strength and stiffness are real and shared across
all rows. The two extreme weak readings alone force that much separation.
With integer strength, the optimum occurs at 1 and requires between
1.34981 and 1.34983 widths.

Allow each of the twelve comparison values to move independently by at
most *r* in absolute units. Leave widths fixed and allow both real
parameters to be chosen again after seeing the shifts. Every such table
can be fit within one width exactly when
[*r* ≤ 0.0000004](RecognitionPhysics/Derivation/Constants/FourLoopPerturbation.lean)
for *r* ≥ 0. This is a worst-case inequality for these inputs. It assigns
no confidence level or probability to the fit.

**What do neutrino measurements determine together?** In a model with
three nonnegative squared masses, consistent signed differences leave a
[common shift](RecognitionPhysics/Derivation/ConstantsOfNature/NeutrinoGapRay.lean).
Among spectra with these differences, a weighted sum identifies the spectrum
exactly when the [weights have nonzero total](RecognitionPhysics/Derivation/ConstantsOfNature/NeutrinoWeightTotal.lean).
The specified value of that sum must also give a nonnegative minimum
squared mass for a solution to exist.
For interval data, the [possible mass sums](RecognitionPhysics/Derivation/ConstantsOfNature/NeutrinoKnownMassSum.lean)
depend on which spectra meet all constraints at once. A finite set of
candidates suffices to characterize the range. When the total weight is
zero and the data are feasible, there is no upper bound. If the weights
are unknown but nonnegative and sum to one, a
[separate theorem](RecognitionPhysics/Derivation/ConstantsOfNature/NeutrinoUnknownMassSum.lean)
gives the exact range with three possible lower witnesses and three
possible upper witnesses.

In one [example](RecognitionPhysics/Derivation/ConstantsOfNature/NeutrinoMassExample.lean),
suppose 0 < *A* ≤ *B*, every signed difference of squared masses lies in
[−*B*, *B*] and their mean lies in [*A*/3, *B*/3]. Each squared mass can
individually take any value from 0 to *B*. The three cannot all reach zero
or all reach *B* together. The possible sums of the masses fill exactly
[√*A*, √(3*B*)]. These bounds assume the supplied data. They give no
measured mass.

**Do the central weights predict the inverse coupling?**
Take the radius two lattice with unit steps along three axes.
Give the six outward transitions equal probabilities and the center
a weight of φ times the weight at each neighboring site.
A [necessary and sufficient condition](RecognitionPhysics/Derivation/Constants/ExitCalibration.lean#L75)
describes the possible exit rates. An [exact match and a miss](RecognitionPhysics/Derivation/Constants/ExitCalibration.lean#L119)
of the supplied inverse coupling are both possible when the other
weights can vary. To fit within three quoted widths, the
[normalized sum beyond each neighbor](RecognitionPhysics/Derivation/Constants/ExitCalibration.lean#L105)
must lie strictly between 2.005643 and 2.005645. The
[sum depends on the exit rate](RecognitionPhysics/Derivation/Constants/ExitBalance.lean#L55).
A prediction needs an independent law fixing the weights and
a physical justification of the loop formula.

If every first neighbor weighs at most 1/φ of the center, an exit
probability of at least 0.879 [forces some second-shell weight](RecognitionPhysics/Derivation/Constants/RadialWeight.lean#L26)
below 37.4% of the central weight. The six transition probabilities
may differ. Assigning each site the weight of the center multiplied
by φ to the power of minus its distance [gives a unique positive solution](RecognitionPhysics/Derivation/Constants/RadialSolution.lean#L32)
for every positive central weight. Its exit rate is below 0.879
and [misses the three-width test](RecognitionPhysics/Derivation/Constants/RadialWeight.lean#L58).
Using distance as the argument of the response weight is an extra
assumption. This result concerns the radius two ball.

### Geometry and gravity

**When do six numbers give the volume of a tetrahedron?**
Put 3, 15, 35, 2, 14 and 2 into the squared edge slots 01, 02, 03,
12, 13 and 23. The Cayley–Menger cubic gives 440, hence a formal squared
volume of 55/36. No Euclidean tetrahedron has these edges. A principal
minor of its proposed edge Gram matrix is −19.

For *n* + 1 labelled points, a symmetric table with zero diagonal
comes from squared distances in real *n*-space exactly when the
[edge Gram matrix](RecognitionPhysics/Geometry/CayleyMengerGram.lean)
is positive semidefinite. The formal squared volume is its determinant
divided by (*n*!)². The [volume proof](RecognitionPhysics/Geometry/CayleyMengerVolume.lean)
slices the coordinate simplex, then transports the measure to the
convex hull. In dimension *n* this proves the formula even for repeated
vertices. In any other finite ambient dimension it agrees with squared
ambient volume exactly when the vertices are affinely dependent and
their affine span is proper. Both sides then vanish.

**Can the quadratic integral distinguish the action from its scale?**
For a finite nonempty real symmetric matrix *A*, the damped weight
has exponent (i*a* *x*ᵀ*A x* − ε *x*ᵀ*x*)/2 with ε > 0.
Its [normalized second moments](RecognitionPhysics/Gravity/SevenGaps/Title1QuantumGaussian.lean)
form the matrix (ε*I* − i*aA*)⁻¹. Inverting it
[recovers](RecognitionPhysics/Gravity/SevenGaps/GaussianCalibration.lean)
exactly ε and *aA*, even for singular *A*.

Set *a* = 1/ℏ and suppose κℏ = 2π/log 2. The moments determine κ*A*.
Multiplying both *A* and ℏ by the same positive factor and dividing κ
by it leaves the entire weight unchanged. One independently fixed
nonzero entry of *A* removes this freedom. The physical identification
of the form and the scale still requires a calibration.

**Which symmetries force three directions?**
Take a real bilinear map from two vectors to another vector in the same
coordinate space. Suppose reversing any two axes in both inputs reverses
just those axes in the output for every input pair. If [exchanging the
inputs](RecognitionPhysics/Derivation/Foundation/OrderSensitiveBracket.lean)
changes even one output, the space has dimension three. A nonzero output
alone also permits [multiplication on a single axis](RecognitionPhysics/Derivation/Foundation/ExceptionalDirections.lean).

In three dimensions the specified quarter turn and cycle of axes force a
[unique multiple of the cross product](RecognitionPhysics/Derivation/Foundation/EqualAxisGains.lean).
A [reflection](RecognitionPhysics/Derivation/Foundation/PolarAndAxial.lean)
then gives the opposite of the reflected output. The
[links to pointing and linked circles](RecognitionPhysics/Derivation/Foundation/SpatialSignatureLinks.lean)
show that several existence tests select the same dimension. Which
physical response implements such a map is a separate question.

**When do two circles detect dimension three?** In a standard sphere
of dimension D, ask for two disjoint embedded circles. Require the second
to induce a nonzero map on first singular homology with integer coefficients
in the complement of the first.
[Such a pair exists exactly when D = 3.](RecognitionPhysics/Foundation/LinkedCircles.lean)
In the three-sphere, the two coordinate circles work. Normalizing the last
two coordinates gives a retraction of the complement onto the second circle.
A physical inference requires both the sphere model and the presence of a
pair meeting this condition.

**Which spatial hypotheses force three dimensions?** The [bracket argument](RecognitionPhysics/Derivation/Foundation/SpatialRotationBracket.lean) assumes a nonzero alternating bracket, a positive pairing and the stated rotation laws. A [cross product](RecognitionPhysics/Derivation/Foundation/SpatialCrossProductWitness.lean) supplies a three-dimensional example. The [axis response](RecognitionPhysics/Derivation/Foundation/MaxwellLocalExchange.lean) gives an explicit pair of nonzero responses with the required compatibilities.

**What can boundary data determine?** In [two cells sharing a face](RecognitionPhysics/Holography/CellGluedPair.lean), three exterior parities determine the interior parity because every vertex away from the shared face appears twice. The [finite entropy bound](RecognitionPhysics/Information/FiniteEntropyBound.lean) and [cosmological cell model](RecognitionPhysics/Cosmology/FiniteCellBoundary.lean) give separate results with their own assumptions.

**How much can an outside observer recover?** In the
[two-cell model](RecognitionPhysics/Holography/CellGluedPair.lean), each
vertex carries a bit. A face reports true when an even number of its four
bits are true. The ten outside readings determine the reading of the shared
face. They leave exactly 32 possible assignments to the twelve vertices.

Write the readings in [their defined order](RecognitionPhysics/Derivation/Holography/PairCoordinates.lean)
as `[a,b,u,v,w,z,r,s,t,q]`. The end faces are `a,b`. The list occurs
[if and only if](RecognitionPhysics/Derivation/Holography/PairRecords.lean)
the following three equations hold, where ⊕ means exclusive or.

```text
u ⊕ v     = w ⊕ z
r ⊕ s     = t ⊕ q
a ⊕ u ⊕ v = b ⊕ r ⊕ s
```

The last equation gives the [shared face](RecognitionPhysics/Derivation/Holography/PairSeams.lean)
from either end. Pick `a,u,v,w,r,s,t` freely. The equations then fix
`z,q,b`. Exactly 128 lists occur, 64 for each value of the shared face.
The [five further bits](RecognitionPhysics/Derivation/Holography/IndependentReadings.lean)
needed to recover the entire configuration can be taken as
`V₀ ⊕ V₂, V₀ ⊕ V₁, V₀, V₄, V₈`, with vertices numbered from zero.

For an open chain of *n* ≥ 1 cells the left end and the first three side
readings of each cell can still be chosen freely. Starting at the left,
combine the current face with the first two side readings by exclusive or.
This gives the next face, including every interior face along the chain.

| Quantity | Exact count |
| --- | ---: |
| [Possible outside lists](RecognitionPhysics/Derivation/Holography/ChainRecords.lean) | 2^(3n+1) |
| [Vertex assignments for one valid list](RecognitionPhysics/Derivation/Holography/CellCoordinates.lean) | 2^(n+3) |
| Outside lists for any fixed sequence of interior face readings | 2^(2n+2) |
| Vertex assignments for that sequence | 2^(3n+5) |

[The last two counts](RecognitionPhysics/Derivation/Holography/ChainSeams.lean)
use the number of interior faces, *n* − 1, as their Lean parameter.
The counts follow from explicit bijections for this parity rule and chain
geometry. They require no probability distribution.

**Which variations leave a cosmological constant undetermined?**
On ℝ⁴ let the metric be smooth, symmetric and nondegenerate. With the
[stated curvature convention](RecognitionPhysics/Physics/Gravity/Geometry.lean),
stationarity of the Einstein-Hilbert action under every smooth compactly
supported symmetric inverse-metric variation gives Ric = 0.

Restrict the tests to variations that preserve volume density to first
order at every point. Now [stationarity is equivalent](RecognitionPhysics/Physics/Gravity/TraceFreeStationarity.lean)
to Ric = Λ*g* for one real number Λ on the whole chart. To see why it
must be constant, suppose Ric = *L*(*x*) *g*. The scalar curvature is
4*L*. The [contracted Bianchi identity](RecognitionPhysics/Physics/Gravity/ContractedBianchi.lean)
gives 2∂ₖ*L* = 4∂ₖ*L*. This forces every partial derivative of *L* to
vanish. The [divergence of the Einstein tensor](RecognitionPhysics/Physics/Gravity/EinsteinConservation.lean)
vanishes for every such metric, independently of stationarity.

Requiring zero first variation of volume only after integration
[selects exactly the same metrics](RecognitionPhysics/Physics/Gravity/CosmologicalAction.lean).
One [additional direction with nonzero integrated trace](RecognitionPhysics/Physics/Gravity/VolumeDirection.lean)
suffices to force Λ = 0. These tests integrate differences with compact
support, so the entire space can have infinite volume.

For the [density (R − 2Λ)√|det g|](RecognitionPhysics/Physics/Gravity/CosmologicalEquation.lean),
stationarity under all the original variations is equivalent to
*G* + Λ*g* = 0. The [explicit metric](RecognitionPhysics/Physics/Gravity/CosmologicalExample.lean)
*q* diag(−1, exp(2*x*₀), exp(2*x*₀), exp(2*x*₀)) realizes Λ = 3/*q*
for every nonzero real *q*. Taking *q* negative reverses the overall
metric sign. The example distinguishes the two tests without assigning
a numerical value to Λ in nature.

**Which Hodge maps can have nonnegative energy at every site?**
In the four-dimensional [discrete model](RecognitionPhysics/Physics/Electromagnetism/MaxwellDEC.lean),
the map *H* on degree-two forms is real linear and satisfies *H*² = σ*I*.
Suppose every site *i* has *xᵢ* (*Hx*)ᵢ ≥ 0 for every field *x*.
On nonempty labels the interface [admits exactly σ ≥ 0](RecognitionPhysics/Physics/Electromagnetism/HodgeRigidity.lean#L113).
At every site [*H* multiplies by √σ](RecognitionPhysics/Physics/Electromagnetism/HodgeRigidity.lean#L60).
In particular σ = 1 forces the identity. The existence proof constructs an
algebraic map. It makes no assertion about a metric realizing it.

What changes if we require only the sum of these products to be
nonnegative for every field on a finite set? For σ ≥ 0
[the same scalar is forced](RecognitionPhysics/Physics/Electromagnetism/TotalEnergy.lean#L91).
For σ < 0 [every sum vanishes](RecognitionPhysics/Physics/Electromagnetism/TotalEnergy.lean#L117)
and applying *H* multiplies the sum of squares by −σ. A
[quarter turn on two sites](RecognitionPhysics/Physics/Electromagnetism/TotalEnergy.lean#L141)
has square −*I*. The two terms can have opposite signs and cancel,
so this example fails the test at individual sites.

**Does preserving volume at each point give a different equation?**
The allowed metric paths differ. On every smooth metric in the chart
model [a path can redistribute volume](RecognitionPhysics/Physics/Gravity/ExactVolume.lean#L123)
with exactly zero net change. Yet stationarity of the action under
either exact constraint gives
[the same condition](RecognitionPhysics/Physics/Gravity/ExactVolume.lean#L110).
The Ricci tensor must equal a constant times the metric, with a unique
constant for that metric. The [exponential example](RecognitionPhysics/Physics/Gravity/ExactVolume.lean#L116)
allows a nonzero constant. Using [all admissible paths](RecognitionPhysics/Physics/Gravity/PathAction.lean#L81)
forces the Ricci tensor to vanish.

For a constrained stationary metric, vary it along one path whose volume
derivative is nonzero. Divide the action derivative by twice the volume
derivative to [read the constant](RecognitionPhysics/Physics/Gravity/ExactVolume.lean#L190).

**Do three luminosity densities determine a cutoff?**
Assume the Schechter form used here and take logarithms of three
positive densities at relative luminosities 1, *u* and *v*, with
1 < *u* < *v*. [Two readings](RecognitionPhysics/Derivation/Astrophysics/LuminosityProfile.lean#L78)
allow any inverse cutoff. With three readings a
[positive finite cutoff exists uniquely](RecognitionPhysics/Derivation/Astrophysics/LuminosityProfile.lean#L122)
exactly when the specified logarithmic bend is positive. The result
determines the parameters within this family. Which family describes
a population is an observational question.

If the log readings vary independently within intervals,
[the entire range of inverse cutoffs](RecognitionPhysics/Derivation/Astrophysics/LuminosityBounds.lean#L74)
is attainable, endpoints included. The comparison cost of two
positive densities [sets a radius in log space](RecognitionPhysics/Derivation/Astrophysics/LuminosityComparison.lean#L65).
This gives [an exact test for a positive inverse cutoff](RecognitionPhysics/Derivation/Astrophysics/LuminosityComparison.lean#L105)
under a common cost allowance.

**Which particle counts can a cooling gas distinguish?**
In the massless gas model, take a coupled bath and a decoupled
population. The specified entropy per photon is equivalent to
[a number ratio of 9/11](RecognitionPhysics/Derivation/Cosmology/FermionNumbers.lean#L80).
A positive number ratio together with the energy ratio
[identifies both counts](RecognitionPhysics/Derivation/Cosmology/BathReadings.lean#L87)
when the readings are realizable. If both ratios vanish,
[any initial coupled count is possible](RecognitionPhysics/Derivation/Cosmology/BathReadings.lean#L45).

At this entropy, take a closed energy interval centered on the first
allowed value. It [isolates the counts (4, 6)](RecognitionPhysics/Derivation/Cosmology/EnergySeparation.lean#L99)
exactly when its radius is smaller than the gap to the next value.
[The counts (26, 27) enter at equality](RecognitionPhysics/Derivation/Cosmology/EnergySeparation.lean#L93).
The model supplies these alternatives. Selecting one requires data.

**What survives when a quadratic form has zero modes?**
Take a finite real symmetric matrix *A*, scale it by *a* and let
the positive damping ε tend to zero. In the Gaussian two-point
function, [the term proportional to 1/ε](RecognitionPhysics/Gravity/SevenGaps/GaussianBoundary.lean#L47)
has the projection onto the kernel of *aA* as its coefficient.
An [individual entry has a finite limit](RecognitionPhysics/Gravity/SevenGaps/GaussianBoundary.lean#L90)
exactly when that entry of the projection vanishes.

The imaginary part has a finite limit. It takes the reciprocal on
the nonzero modes and vanishes on the kernel.
[Apply the operation again at scale one](RecognitionPhysics/Gravity/SevenGaps/GaussianRecovery.lean#L35)
to recover *aA*. The response therefore
[determines the scaled form](RecognitionPhysics/Gravity/SevenGaps/GaussianRecovery.lean#L59).
It leaves the physical choice of action and its absolute calibration
to be supplied.

### Quantum states and fields

**What do fifteen integer matrices generate over the complex numbers?**
They generate the full product of four matrix algebras. In each of four
16 × 16 blocks, number the positions from 0 to 15. Flipping the first
bit interchanges position 0 with 8, 1 with 9, and so on. The corresponding
sign is +1 at positions 0 through 7 and −1 at positions 8 through 15.
[These matrices](RecognitionPhysics/Derivation/Foundation/Pauli/Data.lean)
give four flips and four signs inside each block. Two further signs
distinguish the four blocks.

The [ten membership theorems](RecognitionPhysics/Derivation/Foundation/Pauli/Membership.lean)
apply under any unital ring map from this product of integer matrix rings
into a complex algebra. If a complex subalgebra contains the images of the
fifteen specified generators, it contains the images of all ten targets.

1. Start with the identity. Each of the next 1,023 entries in a
   [table of matrices](RecognitionPhysics/Derivation/Foundation/Pauli/BasisMembership.lean)
   satisfies *dB = GC*, with *G* a generator, *C* an earlier entry and
   *d* equal to 1 or 4. This proves membership by induction.
2. [Integer identities](RecognitionPhysics/Derivation/Foundation/Pauli/Identities.lean)
   express multiples of the targets as sums. For example, 24 times the
   first flip is a [sum of 136 terms](RecognitionPhysics/Derivation/Foundation/Pauli/Terms.lean).
   The ten sums use 2,615 terms altogether.
3. Apply the map and [divide by the nonzero scalar](RecognitionPhysics/Derivation/Foundation/Pauli/MembershipTools.lean)
   in the complex algebra. The argument requires no linear independence of
   the table. Algebraic membership leaves physical implementation open.
4. Select one diagonal entry using the product of six factors of the
   form 1 ± Z, where each Z is one of the signs. This isolates 64 times
   a single matrix unit. The flips move its column to any position in
   the same block. Complex linear combinations of these units give
   [every tuple of four matrices](RecognitionPhysics/Derivation/Foundation/Pauli/BlockSpan.lean).
   The 1,024 matrix units form a basis. The result allows independent
   entries within all four blocks and makes no assertion about coupling
   distinct blocks.

Most of the files in this calculation establish individual matrix entries
or rows. Import `RecognitionPhysics.Derivation.Foundation.Pauli.Membership`
for the ten results. For the generation theorem, import
`RecognitionPhysics.Derivation.Foundation.Pauli.BlockSpan` and see
`RecognitionPhysics.Derivation.Foundation.Pauli.generator_adjoin_eq_top`.

**Are the 1,024 products themselves a basis?**
Yes. Generation alone would allow repeated or dependent products.
For this particular table, read the entries in block, row and column
order. At each position *r*, an [integer combination](RecognitionPhysics/Derivation/Foundation/Pauli/ProductPivots.lean)
of the products vanishes in all earlier positions and is nonzero at *r*.
The resulting triangular family is independent. It lies in the span of
the 1,024 products, in a space of dimension 1,024. Therefore each tuple
of four complex matrices has [one expansion in the original table](RecognitionPhysics/Derivation/Foundation/Pauli/ProductBasis.lean).

To verify the pivots, the proof treats entry *j* as the coefficient
of *B*ʲ with *B* = 2²⁸. Each input entry has magnitude at most 128.
For each combination, 128 times the sum of the absolute coefficients
is strictly less than *B*. Under this [strict bound](RecognitionPhysics/Derivation/Foundation/Pauli/ProductCertificate.lean),
divisibility by *B*ʳ forces each of the first *r* entries to vanish.
Failure of divisibility by *B* to the power (*r* + 1) gives the pivot.
Lean also verifies that the [decoded entries](RecognitionPhysics/Derivation/Foundation/Pauli/ProductRows.lean)
match the original matrices.

**Must the fifteen generators act on exactly 64 dimensions?**
In the four-block algebra, each block is a complex 16 by 16 matrix.
Take a unital complex representation. Its
[coordinate decomposition](RecognitionPhysics/Derivation/Foundation/Pauli/BlockCoordinates.lean#L113)
assigns a multiplicity space to each block. The action is
[faithful](RecognitionPhysics/Derivation/Foundation/Pauli/Multiplicity.lean#L24)
exactly when all four spaces are nonzero. In finite dimension,
[the dimension of the representation](RecognitionPhysics/Derivation/Foundation/Pauli/Multiplicity.lean#L48)
is sixteen times the sum of their dimensions. This gives
[a minimum of 64](RecognitionPhysics/Derivation/Foundation/Pauli/Multiplicity.lean#L55).
[One copy of each column space](RecognitionPhysics/Derivation/Foundation/Pauli/Multiplicity.lean#L109)
attains it. [Left multiplication on the algebra](RecognitionPhysics/Derivation/Foundation/Pauli/Multiplicity.lean#L120)
also gives a faithful action, in dimension 1,024.

A linear map intertwining all fifteen generators amounts to
[four linear maps](RecognitionPhysics/Derivation/Foundation/Pauli/GeneratorSymmetries.lean#L72),
one between the two multiplicity spaces for each block.
[Every such choice works](RecognitionPhysics/Derivation/Foundation/Pauli/GeneratorSymmetries.lean#L89).
A physical reason for selecting a particular representation would
be additional information.

#### Matrix proof memory and build order

In one build an individual process used about 31.5 GiB of resident
memory. Parallel builds can use much more. For a machine with
limited memory, build the 355 modules one at a time before building
the library. From the repository root,
after fetching the Mathlib cache, run this with Python 3.9 or later.

```sh
python3 - <<'PY'
from graphlib import TopologicalSorter
from pathlib import Path
from subprocess import run

folder = Path('RecognitionPhysics/Derivation/Foundation/Pauli')
prefix = '.'.join(folder.parts) + '.'
imports = {}
for path in sorted(folder.glob('*.lean')):
    names = [line.split()[1] for line in path.read_text().splitlines()
             if line.startswith('import ')]
    imports[prefix + path.stem] = [n for n in names if n.startswith(prefix)]
assert len(imports) == 355
for module in TopologicalSorter(imports).static_order():
    run(['lake', 'build', '+' + module], check=True)
PY
```

For just the matrix argument, the last theorem in
`RecognitionPhysics.Derivation.Foundation.Pauli.ProductBasis` gives
uniqueness of the coefficients. The full library audit also verifies
the other modules in the repository.

**When is the state after a measurement determined?**
In three dimensions, ask whether a system is in the plane of the first
two coordinates. On a yes answer, interchange the two coordinates.
All outcome probabilities agree with those of projection onto the
plane, and immediate repetition gives the same answer. The first basis
state has become the second. A later question can tell the difference.

For a Hermitian projection *P*, let *Q* = 1 − *P*. Consider a pair of
finite Kraus families on the same finite complex space. The
[measurement theorem](RecognitionPhysics/Derivation/Quantum/SharpUpdate.lean)
characterizes when the two unnormalized branches are exactly *PXP* and
*QXQ* for all matrices *X*. Three conditions are necessary and sufficient.

1. The first branch has zero trace weight on *Q* / tr(*Q*).
2. The second has zero trace weight on *P* / tr(*P*).
3. Discarding the outcome leaves every density matrix commuting with *P*
   unchanged.

Omit a test on an empty subspace. The zero weights force each Kraus
operator to vanish on the wrong subspace. The last condition then fixes
the action within each subspace and rules out the exchange above.

For the first outcome with positive weight, the resulting state is
*PρP* / tr(*Pρ*). The proof extends the branch formula to states
correlated with any finite reference. It also relates the outcome
weight to the [amplitude reading](RecognitionPhysics/Derivation/Quantum/BornTrace.lean)
under its reading law, density factorization and trace-preserving
preparation hypotheses. Whether a particular measurement preserves all
compatible states is a separate physical question.

**Can observations at two times determine the generator of a quantum evolution?**
Assume a calibrated clock and evolution by exp(*itH*) for a fixed
finite Hermitian matrix *H*. Pick a finite family of Hermitian
involutions, each with both signs present. For each one, send the
uniform state on its positive eigenspace. At each time compare against
the projection onto the subspace predicted by the candidate generator.

Suppose every test has probability one at time 1 and at an irrational
time θ. If only scalar matrices commute with all the involutions,
the [two generators differ by a scalar](RecognitionPhysics/Derivation/Quantum/Generator.lean).
They act identically on states at every time, even on states entangled
with a finite reference. Equal traces fix the scalar. If the time-one
channel is already known, only the observations at θ are needed.

Agreement extends from the samples to all integer combinations of
1 and θ, then by continuity to all real times. Differentiating at zero
gives the same commutator with every matrix. Three limits to this
argument are instructive.

* For rational θ = *p*/*q*, the traceless generators zero and
  diag(2π*q*, −2π*q*) produce identical unitary matrices at both times.
* If a nonscalar matrix commutes with every test, different generators
  of equal trace can pass the comparisons at every time.
* With any finite set of sample times and positive tolerance,
  arbitrarily large traceless generators can appear that close to
  the identity evolution at each sample. With a common norm bound,
  sufficiently accurate probabilities and traces instead give any
  prescribed accuracy for the generator. The proof of `stable`
  gives existence of a tolerance, with no numerical rate.

**Can a perfect score identify the evolution?** Optimizing the measurement
separately at every time can hide all the motion. The generators zero and
diag(2π, −2π) have the same trace and give the same channel at time one.
With all binary measurements available, both achieve perfect X and Z
scores at every time. [Fixing the measurements](RecognitionPhysics/Derivation/Quantum/SampledEffects.lean)
predicted by the zero generator distinguishes the two at any irrational time.

For a unitary *U* and a sharp test *P*, a perfect supremum requires the
projector *UPU*† in the [closure of the available effects](RecognitionPhysics/Derivation/Quantum/AvailableEffects.lean).
Test only these [predicted projectors](RecognitionPhysics/Derivation/Quantum/PredictedEffects.lean).
When only scalar matrices commute with all the tests, perfect scores
identify the specified unitary channel on every finite reference.
Otherwise a [dephasing example](RecognitionPhysics/Derivation/Quantum/EffectCriterion.lean)
passes the tests while losing a cross term.
For a fixed prediction between unitary evolutions with outcome ranks
*p* and *q*, the [exact weight](RecognitionPhysics/Derivation/Quantum/EffectLoss.lean)
converting a normalized score deficit into a rank-weighted miss is
2*pq*/(*p* + *q*).

**How fast does uncertainty in the generator shrink?**
Give each missed probability a weight equal to the rank of its tested
projection. Let δ bound the sum of these weighted losses at times 1
and θ. Suppose the two generators have equal traces, and the tests
have positive commutator gap κ. Take integers *m*, *n* with
*t* = *m* + *n*θ > 0 and 4(‖*H*‖ + ‖*G*‖)*t* ≤ 1. Then the
[operator norm difference](RecognitionPhysics/Derivation/Quantum/GeneratorSharpness.lean)
satisfies

    ‖H − G‖ ≤ 4 (|m| + |n|) √(2δ/κ) / t.

For example, when both norms are at most one and θ = √2, take
*t* = 5√2 − 7. The [short-time estimate](RecognitionPhysics/Derivation/Quantum/GeneratorRate.lean)
uses a combination of the two predictions. It requires no third
observation. For any irrational θ and fixed norm budget one can
choose the integers before seeing either generator.
[Unequal traces](RecognitionPhysics/Derivation/Quantum/GeneratorTests.lean)
contribute an additional term 2 |tr *H* − tr *G*| divided by the
dimension. For the three cyclic tests in dimension *d* ≥ 3 one may
take κ = 1/(*d*(2*d* + 1)).

The square root is necessary. In dimension at least two and within
any positive norm budget, a traceless generator compared with zero
can have losses at most δ while its norm is a fixed positive multiple
of √δ for all sufficiently small δ. These bounds concern probabilities.
Converting observed counts to probability intervals requires a
sampling model.

**When does perfect recovery imply a single unitary step?**
Consider a trace-preserving finite quantum channel with input dimension
*d* ≥ 1 and output dimension *m*. If it permits [exact recovery](RecognitionPhysics/Derivation/Quantum/UnitaryStep.lean)
including every finite reference, then *m* ≥ *d*. Below 2*d* the channel
must act by a single isometry. At 2*d*, sending a matrix *X* to two
diagonal blocks *X*/2 preserves every sharp decision and allows recovery,
yet no single isometry gives this channel.

On the same input and output space, exact recovery is equivalent to
conjugation by a unitary. Perfect scores on the specified sharp tests
guarantee this for every such channel exactly when only scalar matrices
commute with all the tests. The proof gives a differentiable unitary
path to that step. Its endpoint alone supplies no physical clock or
preferred generator.

**Does a unitary step always lower the total mode cost?**
The [eight-point Fourier transform](RecognitionPhysics/Derivation/Quantum/ModeCost.lean)
can strictly increase the sum of the costs of the eight magnitudes.
It preserves normalization, and every magnitude can be positive both
before and after the step. Among unitary maps, requiring this cost
never to increase on all such signals permits exactly permutations
of coordinates with a phase multiplier on each. These maps preserve
the cost exactly. The cost premise in `UnitaryEvolution` therefore
restricts which inner-product preserving maps it describes.

**Why does locality matter for probabilities?** On eight modes, suppose one function of the magnitude of each amplitude gives that mode’s contribution to the total. With normalization and the stated two-branch calibration, the [result is the sum of squared magnitudes](RecognitionPhysics/Derivation/Foundation/BornRuleForcing.lean). The same file constructs a rule that passes the calibration, respects phases and adds over disjoint sets, yet differs on a mixed signal. Its weight for a mode can depend on the other modes. For [countably many orthogonal outcomes](RecognitionPhysics/Derivation/Foundation/BornLawCarrierScope.lean), finite dimension makes the support finite.

**When does a positive partial transpose guarantee separability?** For two factors of dimensions `d, e ≥ 2`, the [equivalence](RecognitionPhysics/Derivation/Quantum/ChainInterop/PositiveMaps/FiniteSeparable.lean) holds exactly when `d e ≤ 6`. The same threshold determines whether [every positive map is decomposable](RecognitionPhysics/Derivation/Quantum/ChainInterop/PositiveMaps/PositiveMapBoundary.lean). The [definitions](RecognitionPhysics/Derivation/Quantum/ChainInterop/PositiveMaps/Basic.lean) specify the cones and the matrix conventions. These results concern finite matrix algebras.

**How do the field operators act on the whole space?** The inner product of two [exponential vectors](RecognitionPhysics/Derivation/Quantum/RecognitionFirst/NativePhotonExponentialGram.lean) is the exponential of the one-particle inner product. The [sector density proof](RecognitionPhysics/Derivation/Quantum/RecognitionFirst/NativePhotonExponentialSectorTotality.lean) feeds into the extension of the [Weyl operators](RecognitionPhysics/Derivation/Quantum/RecognitionFirst/NativePhotonExponentialTotality.lean). Composing two displacements adds their arguments and multiplies the result by the stated phase. The [continuum calculation](RecognitionPhysics/Derivation/Quantum/RecognitionFirst/NativeWeylStrongLimit.lean) gives the phase relating translation and modulation.

**How does a self-adjoint operator generate motion?** The proofs construct the unitary flow by bounded approximations. They establish the [group law](RecognitionPhysics/Derivation/Foundation/NativeSelfAdjointFlowGroup.lean) on the whole space and [differentiate the orbit](RecognitionPhysics/Derivation/Foundation/NativeSelfAdjointFlowGenerator.lean) for a vector in the domain. The sign convention gives `i U(t) A x` as the derivative.

**What fixes the ground state of a field?** With strictly positive energy scale the [free field](RecognitionPhysics/Derivation/Foundation/NativePhotonPhysicalVacuum.lean) has a one-dimensional kernel spanned by the vacuum. For a [prescribed source](RecognitionPhysics/Derivation/Foundation/NativePhotonCoherentGround.lean) the construction gives a normalized zero-energy state and a nonnegative expectation on the Hamiltonian domain. A [bounded symmetric perturbation](RecognitionPhysics/Derivation/Foundation/NativePhotonWeightedFieldHamiltonian.lean) of the indicated finite family preserves self-adjointness.

**Which measurements rotate together?** Two real symmetric involutions M and N have the property that every combination `c M + s N` on the unit circle squares to the identity [exactly when they anticommute](RecognitionPhysics/Derivation/Quantum/CHSH/RotationConverse.lean). The converse uses the single pair `c = 3/5, s = 4/5`. For [three complex amplitudes](RecognitionPhysics/Derivation/Quantum/OpenPosting/ThirdOrder.lean) the third-order interference expression vanishes by expanding squared norms.

**What suffices for exact reachability?** A [matrix submonoid](RecognitionPhysics/Derivation/Quantum/CubeExactMatrixReachability.lean) of unitaries contains every unitary if its tangent set contains every skew-adjoint matrix. Applying this result to a particular system requires proving the tangent condition.

### Recovering quantum information

**How much information can a qubit lose at a given pair of scores?**
Test equally likely eigenstates of X and separately of Z. Write *u*
and *v* for the two best oriented scores, normalized by the magnitude
of each nonzero contrast. Supremal scores suffice. Let *D* = 2 − *u* − *v*
and *q* = |1 − *D*|. One decoder acting on the channel output limits the
absolute change in every binary event probability, including on a joint state
with any finite reference, to

> min(1 − *q*², (3 − 2*q*²)/4).

[Using the scores separately](RecognitionPhysics/Derivation/Quantum/QubitPointwise.lean)
improves this guarantee by at least (*u* − *v*)²/2. Near zero the bound
from *D* alone is 2*D* − *D*², consistent with the optimal linear factor
of two. The [least guaranteed errors](RecognitionPhysics/Derivation/Quantum/QubitFrontier.lean)
at *D* equal to 0, 1 − 1/√2 and 1 are respectively 0, 1/2 and 3/4.
With all scoring effects available, guessing alone ensures *D* ≤ 1.
Restricted scoring can give *D* above one. A perfectly reversed
reading is informative too. For that broader class, the optimum is
also 1/2 at 1 + 1/√2 and zero at 2.

At *D* = 1/2 a first lower bound for the general optimum is 2 − √2.
It uses a [two-label measurement](RecognitionPhysics/Derivation/Quantum/QubitBisector.lean)
along the bisector of X and Z. A [reference state](RecognitionPhysics/Derivation/Quantum/QubitProbe.lean)
limits every decoder for this family. An [explicit decoder](RecognitionPhysics/Derivation/Quantum/QubitBinaryRecovery.lean)
attains that limit throughout the family.

**What if the receiver can read an error label?**
For each label *f*, suppose one of four orthogonal unitary errors
acts on the qubit. Orthogonality uses the trace inner product. The
four matrices may depend on the label. Let *p*(*f*,*i*) be the joint
probability of the label and error. A receiver who reads the label
and undoes the most likely error [limits the change](RecognitionPhysics/Derivation/Quantum/QubitFlags.lean)
in every binary event probability to `1 − ∑_f max_i p(f,i)`, even with
a finite reference. One maximally entangled input proves that
[no decoder can do better](RecognitionPhysics/Derivation/Quantum/QubitCeiling.lean).

For this class, put *C* = √2/2. At a given *q* the
[largest possible optimal error](RecognitionPhysics/Derivation/Quantum/QubitEnvelope.lean)
is attained and equals the following piecewise linear function.

| Signal | Error |
| --- | --- |
| 0 ≤ *q* ≤ 1/3 | (3 − *q*)/4 |
| 1/3 ≤ *q* ≤ *C* | (4*C* − 1 − *q*)/(6*C* − 2) |
| *C* ≤ *q* ≤ 1 | (1 − *q*)/(2 − 2*C*) |

For arbitrary channels, these examples give a lower bound.
At *D* = 1/2, [the general optimum](RecognitionPhysics/Derivation/Quantum/QubitComparison.lean)
is strictly above 74/125 and at most 5/8, even when all scoring effects
are available. The exact value remains open.

Allowing fewer scoring effects changes which deficits a given
channel can report. If its two best scores sum to 1 + *r*, varying
the available effects gives [exactly the interval](RecognitionPhysics/Derivation/Quantum/QubitReflection.lean#L44)
[1 − *r*, 1 + *r*]. Put *q* = |1 − *D*|. For 0 ≤ *D* ≤ 2, the
[guarantees at deficit *D*](RecognitionPhysics/Derivation/Quantum/QubitReflection.lean#L120)
are exactly the full-access guarantees at deficit 1 − *q*.
To see one direction, pass the output on with probability *q* / *r*
and otherwise send a flag. If *r* is zero, pass every output on.
This gives a channel with full signal *q*. A decoder for that channel
works after this step for every finite reference. Conversely, taking
the complements of the two best effects reverses both scores.

For the damping channel, one state is fixed and the other jumps to
it with probability 1 − *q*². Take the [unique root](RecognitionPhysics/Derivation/Quantum/QubitCubic.lean)
of *q* *t*³ = 2*t*² − 1 with 0 < *t* ≤ 1. The
[least error](RecognitionPhysics/Derivation/Quantum/QubitDampingExact.lean)
is (1 − *t*²)(2 − *t*²). A channel that allows the opposite jump
attains it for every finite reference. One joint input with a qubit
reference rules out any smaller guarantee. For every 0 < *D* ≤ 7/100
this example [exceeds the labelled optimum](RecognitionPhysics/Derivation/Quantum/QubitDampingEdge.lean)
even with every binary effect available.

**How much can three nearly perfect decisions miss?**
Number the basis vectors modulo *n* with *n* ≥ 3. Two tests send
*i* to −*i* and 1 − *i*. The third fixes the first basis vector and
negates all others. Each decision asks which of two equally likely
eigenspaces supplied a uniformly mixed state. For each test let *u* be
the supremum of success over its available binary measurements.

Let *L* be the sum of the three losses 1 − *u*. For *W*, weight each
loss by the dimension of the larger eigenspace. For every finite
trace-preserving channel in the model, [one decoder](RecognitionPhysics/Derivation/Quantum/ThreeSharpRate.lean)
depending only on the channel restores every binary event probability
to within 4*n*(2*n* + 1)*W*, hence also to within 4*n*²(2*n* + 1)*L*.
The estimate includes joint states with any finite reference.

The powers of *n* are necessary for these tests. In [even dimensions](RecognitionPhysics/Derivation/Quantum/ThreeSharpBarrier.lean)
and [odd dimensions](RecognitionPhysics/Derivation/Quantum/ThreeSharpOdd.lean)
a channel can give *L* ≤ 16/*n*³ and *W* ≤ 8/*n*² even with every binary
measurement available, while every decoder has worst-case error at
least 1/2. A uniform error bound proportional to *L*
therefore needs a coefficient of at least *n*³/32. For *W* it needs
at least *n*²/16. The best coefficients remain open.

**Why do branch readings give the same decisions as trace probabilities?**
A preparation matrix *B* describes the density matrix *BB*†. For each
channel matrix *K* and outcome selector *C*, form the entries of *CKB*.
The [branch law](RecognitionPhysics/Derivation/Quantum/BornResponse.lean)
sums their squared magnitudes. The eight-mode arguments use the same
response function on every additional coordinate. A separate geometric
argument assumes the orthogonal splitting law on the indicated space.

For a trace-preserving finite channel and a complete pair of selectors,
the [two readings](RecognitionPhysics/Derivation/Quantum/BornTrace.lean)
sum to one. Each equals the trace probability for its effect. The
[entire sets of attainable scores](RecognitionPhysics/Derivation/Quantum/BornDecision.lean)
agree for equal priors and the specified affine scoring rule, even if
the supremum is never attained. With nonzero contrast, perfect suprema
for sharp tests force recovery through every finite reference exactly
when only scalar matrices commute with all the tests. This criterion
ranges over channels and available measurements. The quantitative
bound additionally uses a positive gap for the test family.

**When do decisions determine an entire state?** For a trace-preserving finite quantum channel, [the recovery theorem](RecognitionPhysics/Consciousness/SupremumConsequentialDecisionRecovery.lean) specifies which pairs of states must retain their optimal calibrated scores. The contrast must be nonzero. For a qubit, two decisions suffice. The [recovery channel](RecognitionPhysics/Consciousness/FiniteRecoveryChannel.lean) works with every finite reference, including when the input and reference are correlated. The proof takes the quantum carrier and the scoring model as premises. It leaves the experiential interpretation open.

**How many binary decisions can certify recovery of a quantum state?**
[Two suffice for a qubit. Every higher finite dimension needs exactly three.](RecognitionPhysics/Derivation/Quantum/SharpMinimum.lean)
Each test asks which of two complementary subspaces supplied the input.
The two possible states are uniform mixtures on the respective subspaces.
Both subspaces must be nonzero. Perfect preservation means that some
measurement on the output answers that test with certainty. The count
refers to decision problems. It imposes no bound on experimental samples.

* [Three concrete tests](RecognitionPhysics/Derivation/Quantum/ThreeSharpDecisions.lean)
  use two reflections of a cyclic list of basis vectors and one sign
  change. The reflections generate a shift. Commuting with the sign
  change removes the off-diagonal entries touching the first vector.
  The shift repeats that constraint at every vector and makes all
  diagonal entries equal.
* [The criterion](RecognitionPhysics/Derivation/Quantum/SharpCriterion.lean)
  works for any family of these tests. Every trace-preserving Kraus map
  that passes the tests admits a single recovery for all states and
  all finite reference systems exactly when the only matrices commuting
  with every test are scalar multiples of the identity.
* [Any two tests](RecognitionPhysics/Derivation/Quantum/CommonBlock.lean)
  have a common invariant subspace of dimension one or two. Above
  dimension two, [dephasing](RecognitionPhysics/Derivation/Quantum/SharpDephasing.lean)
  between this subspace and its complement passes both tests but erases
  a relative sign. [Two orthogonal pure states](RecognitionPhysics/Derivation/Quantum/ErasedDecision.lean)
  become identical. With equal prior weights, the success probability
  for distinguishing them drops from one to one half.

**What happens when quantum decisions are almost perfect?** A sharp
binary test asks which of two nonzero complementary eigenspaces supplied
a uniformly mixed state. Give each alternative probability one half.
For fixed available effects, output and score calibration, suppose at
least one channel gives perfect score suprema for all the tests. Then perfect scores force full recovery exactly when the only
matrices commuting with every test are scalar multiples of the identity.
Allowing a choice of output and effects, the
[minimum number of tests](RecognitionPhysics/Derivation/Quantum/CalibratedSharpMinimum.lean)
is two for a qubit and three in higher finite dimension. The contrast
may have either sign and must be nonzero.

Fix a finite family with that commutation property and a finite output
dimension. Normalize each oriented score supremum by the absolute
contrast for its test. Given any tolerance *t* > 0, there is a positive
[threshold for the sum of the shortfalls from one](RecognitionPhysics/Derivation/Quantum/SharpStability.lean).
Below it, one trace-preserving recovery restores every binary event
probability to within *t*, for every joint state with any finite
reference. The proof gives the threshold by minimization. The number
of Kraus operators can be any finite number.

The choice of tests matters. Take two qubit tests whose axes approach
each other. For every pair in the [example](RecognitionPhysics/Derivation/Quantum/SharpStabilityBarrier.lean),
only scalar matrices commute with both tests. A channel that erases the
off-diagonal entries can score arbitrarily near perfection on the pair,
even with all effects available. Yet it gives exactly the same output
for two orthogonal pure states. A binary event has probability one for
one state and zero for the other. Every function of the output misses
at least one probability by 1/2 or more.

**Can a decoder work before we choose the tests?** Yes, for the following
finite-dimensional problem. For each sharp binary test use its two
nonzero eigenspaces, equally likely, with a uniformly mixed state in
each. Let *P*ⱼ be the positive projection, *w*ⱼ the larger eigenspace
dimension and *u*ⱼ the supremum of the success probability over the
available binary effects. Equivalently *u*ⱼ is the oriented score
supremum divided by the absolute nonzero contrast.

Suppose every traceless input matrix *X* satisfies
κ ‖*X*‖² ≤ ∑ⱼ ‖*P*ⱼ *X* − *X P*ⱼ‖² in the Hilbert-Schmidt norm.
Some κ > 0 works exactly when only scalar matrices commute with all
the tests. For each trace-preserving channel given by a finite family
of Kraus matrices, [one decoder](RecognitionPhysics/Derivation/Quantum/SharpRate.lean)
bounds the change in any binary event probability by

4 ∑ⱼ *w*ⱼ (1 − *u*ⱼ) / κ.

It works for all joint states with any finite reference and every
qualifying test family. The decoder itself can use unrestricted
trace-preserving operations. The bound has no output dimension or
Kraus count factor.

Take the two fixed X and Z qubit tests and apply Z with probability
*p* between zero and one half, leaving the state alone otherwise.
If the test projections are available, the best success probabilities
are 1 − *p* and 1. The [least possible worst probability error](RecognitionPhysics/Derivation/Quantum/SharpOrder.lean)
is exactly *p* for this phase-reversal channel. This example rules out a
bound that vanishes faster than the sum of the deficits. The damping
example below shows why a uniform bound needs a larger coefficient.

**How accurately do two decisions determine a qubit?** For each of
the X and Z tests, subtract the best available success probability from
one. Call the sum of these two deficits *D*. The tests have equal prior
probabilities within each pair of states. An oriented score supremum
divided by its nonzero absolute contrast gives the corresponding
success supremum.

For every trace-preserving channel with a finite Kraus representation,
[one decoder](RecognitionPhysics/Derivation/Quantum/QubitUpper.lean)
restores all binary event probabilities to within 2*D*. The same
decoder works for every choice of available effects and calibrations
satisfying the score hypotheses, and for all joint states with a
finite reference.

[Two is the least uniform coefficient](RecognitionPhysics/Derivation/Quantum/QubitOptimal.lean).
For example, consider [damping along Y](RecognitionPhysics/Derivation/Quantum/QubitDamping.lean).
It fixes one eigenstate and transfers a fraction 1 − *q*² of the
opposite eigenstate to it, for 0 ≤ *q* ≤ 1. With all effects available,
each test succeeds with probability (1 + *q*)/2. When *q* = 4/5 the
total deficit is 1/5, yet every decoder incurs error at least 9/34.
As *q* increases to one, the ratio of the lower bound to *D* approaches
two. The exact optimum is known at the five deficits listed above.
At a deficit of 1/2 the upper and lower bounds still differ.

**How quickly does recovery improve when a little signal survives?**
For the two qubit tests, divide each score by the absolute value of its
nonzero contrast. Let *D* be the sum of the two deficits from one and
write *q* = |1 − *D*|. For any finite trace-preserving Kraus channel with
a qubit input, [one decoder](RecognitionPhysics/Derivation/Quantum/QubitWeakSignal.lean#L114)
bounds the absolute error in event probability by

    T(q) = 3/4 − q/(4√2).

The channel determines the decoder before we choose the scoring sets,
the finite reference, the joint state or the event. The scoring sets
must admit the specified suprema. They do not limit the decoder.

For 0 ≤ *q* ≤ 1/(2√2), the infimum of uniform error budgets lies
between *T(q)* − *q*²/4 and *T(q)*, both for
[restricted scoring at *D*](RecognitionPhysics/Derivation/Quantum/QubitTangent.lean#L62)
and for [full access at 1 − *q*](RecognitionPhysics/Derivation/Quantum/QubitTangent.lean#L67).
At *q* = 1/(8√2), for instance, the interval is [375/512, 376/512].
A line starting at 3/4 can improve by
[at most 1/(4√2) per unit signal](RecognitionPhysics/Derivation/Quantum/QubitTangent.lean#L105),
even with [full access over an arbitrarily short interval](RecognitionPhysics/Derivation/Quantum/QubitTangent.lean#L80)
starting at zero. The exact optimum at general positive signal remains open.

**Does the square rule require two complex coordinates?**
A single complex coordinate gives a real plane. Assume a nonnegative
count, one on every unit vector, that adds on real-orthogonal parts
whose sum lies in the unit ball. A vector and its negative can use the
same perpendicular part to reach the unit circle. Their counts agree.
For two vectors of equal length, their half-sum and half-difference
are orthogonal. Reversing the half-difference shows that
[equal lengths give equal counts](RecognitionPhysics/Derivation/Quantum/BornRank.lean#L59).

The [exact exception](RecognitionPhysics/Derivation/Quantum/BornThreshold.lean#L54)
to the square rule is real dimension one. For example, length and squared
length give 1/2 and 1/4 on the same vector. The
[earlier dimension test](RecognitionPhysics/Derivation/Foundation/BornLawCarrierScope.lean#L109)
applies to a particular proof. The real and imaginary directions of
[one complex coordinate](RecognitionPhysics/Derivation/Quantum/BornThreshold.lean#L65)
suffice. Testing only Hermitian-orthogonal pairs would allow ordinary
length on that line.

If orthogonal parts sum in norm to a unit vector, their
[counts sum to one](RecognitionPhysics/Derivation/Quantum/BornThreshold.lean#L88),
even for an infinite family. The
[sharp outcome formula](RecognitionPhysics/Derivation/Quantum/BornUnpadded.lean#L86)
still assumes a trace-preserving preparation, a density factorization
and the sharp update.

**Can one pair of states tell us how well recovery will work?**
Split a finite input space by a nontrivial orthogonal projection *P*
and its complement *Q*. Suppose two output operations together
preserve trace and, after the channel, give exactly *PXP* and *QXQ*.
Each operation can use several matrices.

Choose one unit vector in each sector. Send their normalized sum or
difference with equal probability. Let *s* be the best probability of
telling which was sent, optimizing over all binary effects before either output
operation. The [least possible worst error](RecognitionPhysics/Derivation/Quantum/SharpSectorRecovery.lean#L53)
in event probability after recovery is **1 − s**. One decoder attains
it for every finite reference. For a channel on the same space,
[unitary interpolation is possible exactly at *s* = 1](RecognitionPhysics/Derivation/Quantum/SharpSectorRecovery.lean#L83).

The branch assumption matters. [Dephasing](RecognitionPhysics/Derivation/Quantum/SharpSectorRecovery.lean#L122)
can preserve perfect discrimination of a chosen pair and still leave
recovery error 1/2. In the one-matrix case,
[calibrated readings and undisturbed sectors](RecognitionPhysics/Derivation/Quantum/SharpCoherence.lean#L65)
supply a test for the branch assumption.

**Can a reversible shift preserve mode cost at every intermediate time?**
A cyclic shift permutes eight amplitudes and preserves the sum of the
costs of their magnitudes. For every fixed Hermitian interpolation of
this shift and every irrational time,
[some normalized input has higher cost](RecognitionPhysics/Derivation/Quantum/ModeShift.lean#L43).
All eight magnitudes are positive before and after. The input may
depend on the interpolation and time.

Requiring cost never to increase on such inputs at time one and at an
irrational second time is [equivalent to a diagonal generator](RecognitionPhysics/Derivation/Quantum/ModeFlow.lean#L136).
[Relative phases can still change](RecognitionPhysics/Derivation/Quantum/ModeShift.lean#L122).
At a [rational second time](RecognitionPhysics/Derivation/Quantum/ModeShift.lean#L100)
a nondiagonal generator can return to the identity at both samples.

**Can tests on individual purifications certify one common decoder?**
Fix a trace-preserving finite channel with a qubit input. A common
decoder must limit the change in the probability of every binary
event, for every input and every finite reference.
[The minimax result](RecognitionPhysics/Derivation/Quantum/QubitMinimax.lean#L119) reduces this question
to the return probability of a purification of each qubit density.
For an error bound *t* ≤ 1, each density may use its own decoder
to attain return probability at least 1 − *t*.
[One decoder attains the best error](RecognitionPhysics/Derivation/Quantum/QubitSaddle.lean#L130).
For each channel, one qubit density has a purification whose return
probability is [at most one minus the optimal error](RecognitionPhysics/Derivation/Quantum/QubitSaddle.lean#L104)
for every decoder.

For the two specified decisions let *D* be the sum of their
normalized deficits and let *q* = |1 − *D*|. For 0 ≤ *q* ≤ 1,
[the least uniform error budget](RecognitionPhysics/Derivation/Quantum/QubitThreshold.lean#L96)
is characterized by a matrix condition over all admissible channels.
[Below that budget](RecognitionPhysics/Derivation/Quantum/QubitThreshold.lean#L102), a channel and
a purification witness failure. The witnesses can depend on the budget.

**How much does a weak signal improve qubit recovery?**
Write *W(D)* for that least uniform budget. For 0 ≤ *q* ≤ √2/4,
[the error in the quadratic approximation](RecognitionPhysics/Derivation/Quantum/QubitCurvature.lean#L49) satisfies

$$
\left|W(D)-\left(\frac34-\frac{q}{4\sqrt2}-\frac{5q^2}{32}\right)\right|\le\frac{q^3}{2}.
$$

Both decisions [constrain one density](RecognitionPhysics/Derivation/Quantum/QubitJoint.lean#L95).
A [binary example](RecognitionPhysics/Derivation/Quantum/QubitQuadratic.lean#L69) matches
[the general channel bound](RecognitionPhysics/Derivation/Quantum/QubitQuadratic.lean#L54)
through second order. The coefficient 5/32 is exact
[from either side of D = 1](RecognitionPhysics/Derivation/Quantum/QubitCurvature.lean#L89)
and [under full access at deficit 1 − q](RecognitionPhysics/Derivation/Quantum/QubitCurvature.lean#L85).

For any signal from zero to one, [the exact comparison](RecognitionPhysics/Derivation/Quantum/QubitCompact.lean#L127)
fits into a fixed number of matrices. With full access the two optimal
success probabilities sum to 1 + *q*. Can some channel at that signal
force an error of at least *t*? In the [finite test](RecognitionPhysics/Derivation/Quantum/QubitFixed.lean#L31)
choose six branches with four two-by-two Kraus matrices each. The
branches together preserve trace. Choose two binary effects per branch
with total signal at least *q*, and one common density. For every
simultaneous choice of the six conditional qubit decoders, the joint
fidelity at that density must be at most 1 − *t*.
The [restricted comparison](RecognitionPhysics/Derivation/Quantum/QubitCompact.lean#L107)
also includes equality at the optimum. A [direct realization](RecognitionPhysics/Derivation/Quantum/QubitTwelve.lean#L111)
uses twelve output coordinates at signal **at least** *q*. To attain the worst
error at [exactly the requested signal](RecognitionPhysics/Derivation/Quantum/QubitExact.lean#L82),
first [erase just enough of the signal](RecognitionPhysics/Derivation/Quantum/QubitExact.lean#L66).
Then [reduce to six branches again](RecognitionPhysics/Derivation/Quantum/QubitExact.lean#L49).
The optimal readout on the sum must already be optimal on
[each branch](RecognitionPhysics/Derivation/Quantum/QubitOptimalReadout.lean#L61).
This preserves the upper bound on the signal as well as its value.
The [criterion for a numerical formula](RecognitionPhysics/Derivation/Quantum/QubitExact.lean#L96)
has fixed matrix sizes. Finding such a formula remains open here.

### Histories and participation

**How much cost can two participants remove by balancing an exchange?**
Take two active bonds with positive multipliers 4 and 1, directed
oppositely between the same participants. A change confined to these
bonds with zero total log change preserves their product. Changing both
multipliers to 2 lowers the ledger cost from 9/8 to 1/2. Each endpoint
sees a drop of 5/8 in its incident cost. The ledger counts the drop once.

For any two distinct active bonds with multipliers *x* and *y*, the
[balancing action](RecognitionPhysics/Ethics/ConservingPair.lean)
puts both at √(*xy*). Among changes on those bonds with zero total log
change, this gives the unique minimizing ledger. The two bonds retain a
cost of 2*J*(√(*xy*)). The proof uses the same ledger for the whole
exchange and each participant's change in harm. With a third parallel
bond the pair can start with zero aggregate skew and end with nonzero
skew even while the cost falls. Whether the actor has the authority
and means to make the change is a separate question.

**Which differences can a participant observe?** [Local histories](RecognitionPhysics/Exchange/Histories.lean) characterize histories up to interchanging disjoint events. [Closed walks](RecognitionPhysics/Exchange/Walks.lean) determine coordinate equivalence under a reachability condition. There must be an invertible path product from the base to each vertex in the first assignment. The [two-dimensional trace argument](RecognitionPhysics/Exchange/Traces.lean) gives a [scalar criterion](RecognitionPhysics/Exchange/Corollary.lean). The [third central moment](RecognitionPhysics/Exchange/SpectralMoment.lean) has a strict sign for a nonzero positive semidefinite matrix whose rank is less than half the dimension.

**Can every participant be right about the order of events?** Alice
remembers CA before AB, Bob remembers AB before BC, and Carol remembers
BC before CA. Each pair agrees on the whole list it shares. The three
orders together [form a cycle](RecognitionPhysics/Derivation/Exchange/CircularReports.lean).

* For finitely many participants,
  [a common history exists exactly under three conditions](RecognitionPhysics/Derivation/Exchange/SharedHistory.lean).
  Each participant lists only events that involve them. The endpoints
  agree on how often each event occurred. The orders of the occurrences
  contain no cycle. We align repeated copies of an identical event by
  [counting from the end](RecognitionPhysics/Derivation/Exchange/LocalOrder.lean).
  Every solution gives the same order up to adjacent swaps of disjoint events.
* [A transfer of one unit](RecognitionPhysics/Derivation/Exchange/BoundaryTransfers.lean)
  between two members changes both their balances and leaves the total
  unchanged. Restricting the history to events touching a region preserves
  every member's balance. The union formula counts overlapping members once.
* [An evolution depends only on local orders](RecognitionPhysics/Derivation/Exchange/EventEvolution.lean)
  exactly when disjoint events commute. For
  [one complex amplitude per participant](RecognitionPhysics/Derivation/Exchange/UnitaryEvents.lean),
  a two-coordinate unitary at each event gives this commutation, preserves
  all inner products and admits reversal by the adjoints in reverse order.
  If two disjoint events instead act on the same pair of amplitudes,
  [the two orders can give orthogonal outputs](RecognitionPhysics/Derivation/Exchange/SharedCoordinate.lean).
* **Can any difference in local order have an observable consequence?**
  For a given pair of histories, a difference at one participant always
  admits [a finite reversible test](RecognitionPhysics/Derivation/Exchange/FiniteObservation.lean).
  Label a path by the longer of the two local lists. At each event swap
  the adjacent positions with that label from right to left. Only the
  target list can reach the end in that many steps or fewer. Using
  [permutation matrices](RecognitionPhysics/Derivation/Exchange/OrthogonalObservation.lean)
  gives orthogonal unit outputs from a common unit input, with disjoint
  actions commuting. The dimension is at most one plus the length of
  the longer full history. The test can depend on the pair. This proves
  mathematical existence and leaves physical realizability open.

**How much space does one observer need?** Suppose a finite set of
participants exchange directed events with labels from a finite alphabet.
Every event joins two different participants. Each person sees at most
*n* events, in order. Histories agree when one can become the other by
swapping adjacent events that have no participant in common.

With *p* people and *b* labels there are *q* = 2(*p* − 1)*b* possible
[letters for one person](RecognitionPhysics/Derivation/Exchange/IncidentWords.lean).
The shortest exact [local register](RecognitionPhysics/Derivation/Exchange/LocalCapacity.lean)
has 1 + *q* + … + *q*ⁿ states, one for each possible word.
Using a separate register for every person leaves room for combinations
that cannot happen. A report mentioning an event at only one of its
two ends is impossible.

Count just the families of reports that a common history can produce.
[This count is the least dimension](RecognitionPhysics/Derivation/Exchange/ObservationDimension.lean)
of a complex space in which one unit input and one fixed unitary per event
give orthogonal final vectors for every pair of inequivalent allowed
histories. Events on disjoint pairs commute. Orthogonality gives the lower
bound. For the upper bound, a [permutation](RecognitionPhysics/Derivation/Exchange/TracePermutation.lean)
updates the reports at the two ends of an event. At the cutoff it removes
a common initial run so the update remains reversible. Histories within
the bound never need that overflow rule.

With [two people, one label and a cutoff of two](RecognitionPhysics/Derivation/Exchange/JointSize.lean),
the empty word, two single events and four ordered pairs give exactly
seven dimensions. Two independent registers would use 49. Whenever an
event is possible and the cutoff is positive, the joint count is strictly
smaller than the product. If a single event can repeat without limit,
no finite dimension works for every cutoff.

**How do exchanges affect people?** [Physical effects](RecognitionPhysics/Ethics/Effects.lean) relates two successive changes in incident cost and a signed flow change to the active bonds of the ledger. The observations range over all relevant participant and bond pairs. For a supplied comparison profile, the economic transition gives the same physical ledger as the ethical action. Deriving that profile for a particular exchange is a separate question. See also [resource dynamics](RecognitionPhysics/Economics/Foundation/ResourceDynamics.lean) and [composition of virtues](RecognitionPhysics/Ethics/VirtueComposition.lean).

**What can two people do with the resources they have?** In the
[two-person model](RecognitionPhysics/Economics/Foundation/ResourceDynamics.lean),
each person can consume a ready unit, retrieve a stored unit, or use
one unit each of raw stock and effort to make two ready units. Only
ready units can move between people. A pair of additional consumption
counts is [attainable](RecognitionPhysics/Derivation/Economics/Attainable.lean)
exactly when their sum is at most the combined supply. For each person
count ready units, stored units and twice the smaller of raw stock and
effort.

To compare every possible sequence of actions, read the ready units,
stored units and smaller of raw stock and effort for each person.
Compare all six coordinates in the same direction.
[Six is the minimum](RecognitionPhysics/Derivation/Economics/SixReadings.lean)
for any real-valued coordinates with this comparison rule. Calibrate
the readings as six bonds to a shared account. On a realizable ledger
the [current bonds and proposed actions](RecognitionPhysics/Derivation/Economics/PhysicalUpdate.lean)
determine feasibility and, on success, the entire final ledger. The
bonds still leave [unusable supplies](RecognitionPhysics/Derivation/Economics/UnusableResources.lean)
undetermined.

A separate [two-bond example](RecognitionPhysics/Derivation/Economics/Appropriation.lean)
uses ready plus stored units for each person, offset by one and
normalized to individual requirements. Production followed by a
transfer preserves material and lowers whole cost by 7/8. The second
person loses the option to consume and their incident cost rises by 1/4.
The transfer fails the ledger inequality used for consent. The example
specifies both the calibration and the meaning of that inequality.

**What do cost changes reveal if total log flow must stay fixed?**
Give the active bonds and their total log flow. Raise the log flow on
one bond by *t* > 0 and lower it by the same amount on another.
[Read the change in whole-ledger cost](RecognitionPhysics/Derivation/Foundation/ConservingReadings.lean#L65),
counting each bond once. Think of the bonds as points. Join two points
when the comparison is available in either direction.
[These readings determine every multiplier exactly when the graph is connected](RecognitionPhysics/Derivation/Foundation/MissingCut.lean#L125).

A [missing connection across a cut](RecognitionPhysics/Derivation/Foundation/MissingCut.lean#L90)
permits opposite assignments that agree on every reading and on every
participant’s initial cost. [Without the total](RecognitionPhysics/Derivation/Foundation/MissingCut.lean#L59),
even all pair comparisons can miss a difference.

For the error bound, suppose two ledgers have the same active bonds and
total. On each unordered pair, readings in at least one direction differ
by at most ε ≥ 0. How much can a difference of two log flows change?
An absolute change *w* ≥ 0 is
[possible exactly when](RecognitionPhysics/Derivation/Foundation/SharpUncertainty.lean#L101)

    8 sinh(t/2) sinh(w/4) ≤ ε.

[Two bonds attain equality](RecognitionPhysics/Derivation/Foundation/SharpUncertainty.lean#L87).
The bound uses every pair. Access to these comparisons is a premise.
The readings alone confer no authority to change a participant’s bonds.

**When does a boundary separate two readings?**
Suppose that knowing a boundary value leaves two sets of finite
labels. The inside reading depends only on the boundary and the
left label. The outside reading depends only on the boundary and
the right label. If the weights factor into a boundary term and
one local term per side, the [four sums of weights](RecognitionPhysics/Derivation/Information/BoundaryFactors.lean#L78)
give [conditional independence](RecognitionPhysics/Derivation/Information/BoundaryFactors.lean#L91).
When the boundary value has [zero probability](RecognitionPhysics/Derivation/Information/BoundaryFactors.lean#L100),
both products vanish. A [normalized law from additive local energies](RecognitionPhysics/Derivation/Information/BoundaryEnergy.lean#L68)
supplies such weights when its normalization is finite and nonzero.

What if the only information available is the three reading maps?
With measurable singletons, the product identity holds
[for every probability law](RecognitionPhysics/Derivation/Information/BoundaryInformation.lean#L91)
exactly when each boundary value fixes at least one of the two
readings. Which side is fixed may vary with the boundary.
If both sides observe [a shared fair bit](RecognitionPhysics/Derivation/Information/BoundaryInformation.lean#L100)
and the boundary hides it, the readings always agree.
Independence would give the outcome (false, true) probability ¼.

### Estimates and limits

**What survives a large-window or long-wave limit?** A [single central starting cell](RecognitionPhysics/Derivation/Foundation/PostingSpread/WideWindowSpread.lean) gives limiting width √2 |κ| T / |ℏ| for T ≥ 0 and ℏ ≠ 0. In the [four-state dispersion model](RecognitionPhysics/Derivation/Foundation/KeptEnergyMomentum/FourStateDispersion.lean) the squared rescaled rate tends to |d|² + (μ/3)² as the scale approaches zero from above. Equal lengths need not give equal fourth-order corrections. The [axis and diagonal](RecognitionPhysics/Derivation/Foundation/TurningKept/NoQuadrupole.lean) yield 2/5 and −4/15 for the displayed quartic residual.

**What do the atomic energy bounds say?** In the [one-electron variational problem](RecognitionPhysics/Derivation/Foundation/HydrogenUpperBound.lean) with coefficients (1/2, 1, 1), every admissible trial has energy at least −1/2. A family approaching that value makes the infimum exactly −1/2. In the [two-electron problem](RecognitionPhysics/Derivation/Foundation/HeliumBoundedBelow.lean) with coefficients (1/2, 1, 2), the proof gives **−4 ≤ E ≤ −2.9036**. The [13-term trial](RecognitionPhysics/Derivation/Foundation/HeliumTrial13.lean) clears the upper threshold −2.9036 and fails at −2.9037. Another trial could give a smaller value. The failed comparison tells us about this trial alone.

**Where do the integral estimates apply?** The [Cauchy cosine integral](RecognitionPhysics/Derivation/Foundation/WilsonYorCauchyIntegral.lean) evaluates to 2π exp(−a|r|) for the kernel 2a/(a² + y²) and a > 0. A [small-time estimate](RecognitionPhysics/Derivation/Foundation/WilsonYorSmallTimeThetaEnvelope.lean) proves integrability of t^(−s) times the displayed kernel on (0,1] for any real s and positive parameter. A separate [finite counterexample](RecognitionPhysics/Derivation/Foundation/WilsonCommonPathSupremum.lean) explains why the order of operations matters. Choosing a separate maximizing row at each coordinate can increase the sum of fourth powers by an arbitrarily large factor relative to using one row for the whole sum.

**How much does a local measurement determine?** A [finite balance equation](RecognitionPhysics/Derivation/Constants/AlphaGenesis/FiniteBalanceSolvability.lean) has a unique positive solution for positive weights and a symmetric nonnegative coupling. Two [examples](RecognitionPhysics/Derivation/Constants/AlphaGenesis/AlphaVacuumHistoryProbe.lean) agree on an immediate return rate and differ at four steps.

**When does the observation time change a limiting rate?**
Suppose the correlation is the characteristic function of a probability
law μ. For time *T* > 0 and frequency ω the
[window coefficient](RecognitionPhysics/Thermodynamics/ChargeSpectrum.lean#L88) is

    A(ω,T) = T² ∫ sinc²(T(x+ω)/2) dμ(x).

Here sinc(*u*) = sin(*u*)/*u* and sinc(0) = 1.
[Weak convergence suffices at fixed time](RecognitionPhysics/Thermodynamics/ChargeSpectrum.lean#L172).
For a fixed law, [*A* divided by *T*²](RecognitionPhysics/Thermodynamics/ChargeSpectrum.lean#L201)
tends to the mass at −ω.

Let time grow while the law changes. A
[common integrable bound](RecognitionPhysics/Thermodynamics/ChargeSpectrum.lean#L248)
on the absolute characteristic functions gives convergence of *A*/*T*
to the same rate for every sequence of times tending to infinity.
Integrability for each law separately leaves room for
[different answers at zero frequency](RecognitionPhysics/Thermodynamics/ChargeMomentSeparation.lean#L51).
Give weight 1/*N* to a copy of a centered Gaussian compressed by 1/*N*²,
and the remaining weight to the original Gaussian. At time *aN* the
limiting rate increases by *a*, for every *a* > 0.

Even with one common bound, the same Gaussian weak limit and identical
limiting rates at every fixed frequency, the possible finite limits
of log E[exp(*x*)] divided by the sequence index are
[exactly the nonnegative reals](RecognitionPhysics/Thermodynamics/ChargeMomentSeparation.lean#L158).
The example concerns probability laws. Identifying a physical charge
process with one of those laws requires further evidence.

### Further topics

The library also includes [stationary phase integrals](RecognitionPhysics/Gravity/SevenGaps/Title1StationaryPhaseFresnel.lean), [exchange positivity](RecognitionPhysics/QFT/ExchangePositivity.lean), [gauge actions](RecognitionPhysics/Unification/NativeExteriorGaugeAction.lean), [spectral limits](RecognitionPhysics/Thermodynamics/NativeChargeWeakConvergence.lean), [mass and spectral evolution](RecognitionPhysics/Masses/JointPositiveTransferGroup.lean), [distance geometry](RecognitionPhysics/Geometry/CayleyMengerN.lean) and [positive eigendirections](RecognitionPhysics/Mathematics/PerronEigendirection.lean). The [fine-structure calculations](RecognitionPhysics/Constants/FineStructureFourLoopAudit.lean) and [entropy per photon](RecognitionPhysics/Cosmology/EntropyPerPhoton.lean) use explicit inputs. Their conclusions depend on those inputs. The [audit manifest](audit/manifest.json) lists every module and the exact axiom dependencies of the selected results.

## Contents

The tables below highlight selected results. The [module list](audit/manifest.json) and [library imports](RecognitionPhysics.lean) cover the full library.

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
| Symmetry of the 24 bonds | `RecognitionPhysics/Physics/Motion.lean` | Symmetry of the 24-bond quaternion law under unit left and right bond permutations (`law4_sym`, `law4_refl`) and uniqueness of hop-equivariant maps up to a single common real factor on the 24 bonds (`hop_unique`). |
| Born rule, calibration-free ledger forcing, premise independence, and J-cost Gibbs bridge | `RecognitionPhysics/Physics/{BornRule,BornRuleForcing}.lean` | On eight complex modes: (1) `BornRule.lean` proves `modeLocal_born_unique` (mode-locality, normalization, and two-branch `cos² θ` calibration force the Born sector measure) and `mode_locality_load_bearing` (an explicit contextual fourth-power hybrid satisfying normalization, phase invariance, disjoint additivity, and two-branch calibration that disagrees with Born at `(1/2, 1/4, 1/4)`: `2/3` vs `1/2`). (2) `BornRuleForcing.lean` proves a genuinely calibration-free uniqueness theorem (`born_rule_from_ledger_primitives`, `two_register_born_from_ledger_primitives`) from five elementary laws (register-local modulus response with one shared `g`, sector additivity, total normalization, null-register silence, and singleton nonnegativity) via continuity-free scalar rigidity on `[0, 1]` (`unitInterval_additive_nonneg_identity`, `register_response_forced_square`), and proves every one of the five premises strictly load-bearing via five countermodels (four explicit closed-form constructions and one via a `ℚ`-linear functional obtained by extension: `register_locality_load_bearing`, `ledger_read_load_bearing`, `normalization_load_bearing`, `null_register_silence_load_bearing`, and `nonnegativity_load_bearing`). (3) Separately, for the explicit rate profile `recognitionProfile` defined so that `Jcost (recognitionProfile ϑ) = 2 cot ϑ`, the same path-action integral evaluates both complementary two-branch Gibbs weights to `sin² θ` and `cos² θ` (`kernel_match_pointwise`, `measurement_bridge_C_eq_2A`, `weight_equals_born_sin`, `weight_equals_born_cos`, `gibbsCosProb_eq`), `gibbs_normalization_forces_exponent_two` shows `c = 2` is the unique real exponent whose complementary weights sum to `1`, and `modeLocal_born_unique_from_jcost_gibbs` restates the two-branch calibration hypothesis of `BornRule.modeLocal_born_unique` as agreement of `μ` with `gibbsCosProb` (that identification remains an explicit hypothesis). (4) Proves DFT-8 Parseval preservation (`dft8_preserves_norm_sq`, `dft8_preserves_normalized`). Public literature: [Binary Marginal Invariance and the Quadratic Probability Rule in a Cost-Motivated Scalar Amplitude Model](https://recognitionphysics.org/publications/binary-marginal-invariance/BinaryMarginalInvarianceQuadraticRule.pdf) (accepted for publication in *Quantum Studies: Mathematics and Foundations*, Springer Nature, in production, 2026; link is the submitted manuscript), [The Five Postulates of Quantum Mechanics on the Record](https://recognitionphysics.org/publications/five-postulates/FivePostulates.pdf) (preprint, Zenodo `10.5281/zenodo.24246635`, Pith `10.67347/pith.preprint.2026.000075`, explainer at [recognitionphysics.org/anomalies/born-rule/](https://recognitionphysics.org/anomalies/born-rule/)), and [Record-Motivated Commutation Clauses, the Quantum Step, and the Square Rule in a Ledger Frame](https://recognitionphysics.org/publications/commutation-clauses-quantum-step/CommutationClausesQuantumStep.pdf) (preprint, Zenodo `10.5281/zenodo.24638481`). |
| Fine-structure numerical audit | [FineStructure.lean](RecognitionPhysics/Physics/FineStructure.lean) | The linear formula uses a measured reference value of `137.035999177`, slope `0.0794553`, stiffness and two supplied cell values. It gives `137.0246` and `137.0193` to within `0.00005`. The proofs bound rounding errors and propagate the supplied uncertainties. Selecting the matching rule and predicting the coupling independently remain open here. |
| Mass-table ratio algebra | `RecognitionPhysics/Physics/MassTable.lean` | Algebraic derivation of fermion mass ratios from the supplied rung table (`mass_ratio_from_rung_difference`, `general_anchor_ratio`, `same_Z_ratio`), cancellation of the charge-index gap within a charge sector, lepton ratio residuals against tabulated PDG values, and electroweak `W/Z` ratio and `Z` mass bounds. The rungs and gap formulas enter as explicit inputs. |
| Standalone physics results | `RecognitionPhysics/Physics/Standalone.lean` | Four self-contained proofs: (1) Mellin thermal ratio `7/8` (`fermi_bose_ratio`); (2) Standard Model relativistic degrees of freedom `g_* = 28 + (7/8) * 90 = 106.75` (`g_star_derived_eq_decimal`) for the stated relativistic species counts; (3) cosmological amplitude band `0.015 < J(φ)/φ⁴ < 0.018` (`predictedPresentAmplitude_band`); and (4) geometric depth entropy `n (φ + 2) log φ` nats for `n` independent depths (`finDepthEntropy_eq_mul`, `forcedEntropy_eq`). |

### 3. Physical bond-ledger ethics core

- `RecognitionPhysics/Ethics/Core.lean`: Formalizes a physical bond ledger where each bond carries a positive multiplier and mismatch cost `J(x)`. Proves zero cost and zero skew characterize balance (`cost_eq_zero_iff_balanced`, `skewAbs_eq_zero_iff_balanced`), antisymmetry of pair skew (`pairSkew_antisymm`), unique geometric-mean repair conserving total log-flow while strictly lowering cost for an agent incident to both distinct repaired bonds with unequal multipliers and leaving agents incident to neither unchanged (`geom_mean_unique_min_of_product`, `equilibratePair_no_third_party_harm`, `equilibratePair_lowers_participant_cost`), nonnegativity of harm from a balanced baseline (`harm_nonneg`), and negative harm during off-balance repair (`exists_negative_harm_off_balance`). Also proves the logical independence of nonworsening (`ledgerConsent_iff_harm_nonpos`) and authorship from the public [Moral Code specification](https://github.com/jonwashburn/moral-code/blob/main/spec/SPEC.md) (`nonworsening_without_authorship`, `authorship_without_nonworsening`).

### 4. Prospective blind benchmark protocol

- `benchmarks/README.md` and `benchmarks/verify_commitment.py`: Offline, zero-dependency SHA-256 commitment and verification protocol for prospective blind evaluations across three prospective benchmark tracks (detailed in [benchmarks/README.md](benchmarks/README.md)), designed for public anchoring in [ni](https://distinction.one/ni/) alongside independent external timestamps so prospective accuracy can be audited without exposing private engine code.

## How to verify locally

The [matrix proof](#matrix-proof-memory-and-build-order) uses substantial memory.
One process used about 31.5 GiB. On a memory-limited machine, follow the
sequential build instructions after fetching the cache and before the
full build. To verify a single result and its dependencies, use a module
target such as `lake build +RecognitionPhysics.Derivation.Quantum.SharpUpdate`.

Install Lean 4 via `elan` (matching `lean-toolchain`), then run:

```sh
# 1. Source structure, import allowlist, and hygiene check (no Lean build required)
python3 scripts/airlock_lint.py
python3 scripts/airlock_lint.py --selftest

# 2. Fetch prebuilt Mathlib cache and build all 1991 modules plus the audit module
lake exe cache get
# On a memory-limited machine, build the matrix modules sequentially here.
lake build

# 3. Run the every-declaration and headline axiom audit against audit/manifest.json
python3 scripts/audit_axioms.py
python3 scripts/audit_axioms.py --selftest

# 4. Run the blind benchmark commitment verifier self-test
python3 benchmarks/verify_commitment.py self-test
```

## What an exchange history determines

Imagine that every participant gives a complete account of their own exchanges, in order. Can we put those accounts together into a history of the whole? There are two possible ambiguities. Events involving different people may have no agreed order. People may also use different coordinates to describe what passed between them. We can say exactly what survives each ambiguity under the assumptions below.

### Local order without a common clock

An event specifies two distinct participants and its full data. A history is a finite list of events. A participant's local history is the subsequence of events involving that participant, with every event retained in full. Allow two neighboring events to trade places when they have no participant in common.

**Theorem.** Two histories give every participant the same local history if and only if a sequence of allowed swaps takes one history to the other.

**Proof.** Each swap leaves every local history unchanged. For the converse, take the first event $e$ of the first history. It is the first entry in the local histories of both its participants. In the second history, every event before the first copy of $e$ must therefore miss both participants. Move that copy to the front by allowed swaps. Remove the matching first event from each history. The two participants lose the same first entry, and everyone else's local history is unchanged. Repeat on the shorter lists. When one list is empty the other must be empty too, since any remaining event would appear in someone's local history. $\square$

This answers a uniqueness question for histories that exist. A collection of proposed local histories may itself be inconsistent. Also, a single participant's history leaves open what other people did among themselves.

### What closed walks determine

Suppose the pattern of exchanges is given as a directed graph. For a directed edge $e$ from $s$ to $t$, assign a complex square matrix $A_e$ of a common finite size. A walk can use an edge in either direction. Forward travel uses $A_e$ and reverse travel uses its conjugate transpose $A_e^\ast$. These two maps need not be inverses. Write $A(p)$ for the product along a walk, with the first step on the right. Reversing a walk gives the adjoint of its product.

Changing coordinates at each vertex by a unitary matrix $K_v$ gives a second description

$$
B_e=K_t A_e K_s^\ast .
$$

The same $K_v$ must serve every occurrence of $v$. Choose a base vertex $o$. Assume each vertex $v$ can be reached from $o$ by a walk $p_v$ with invertible $A(p_v)$. Other edges may be singular.

**Theorem.** Two assignments $A,B$ on this graph are related by such changes of coordinates if and only if there is **one** unitary $U$ for which

$$
B(c)=U A(c) U^\ast
$$

for every closed walk $c$ starting at $o$.

**Proof.** In a product along a walk the coordinate changes cancel at each intermediate vertex. On returning to $o$ only conjugation by $K_o$ remains.

Conversely, fix the walks $p_v$, taking the empty walk at $o$. Put $P_v=A(p_v)$ and $Q_v=B(p_v)$. Going out by $p_v$ and returning by its reverse gives

$$
Q_v^\ast Q_v=U P_v^\ast P_v U^\ast .
$$

Consequently $K_v=Q_v U P_v^{-1}$ satisfies $K_v^\ast K_v=I$ and is unitary. Now go from $o$ to $s$ by $p_s$, traverse $e$, and return by the reverse of $p_t$. The closed-walk hypothesis gives

$$
Q_t^\ast B_e Q_s=U P_t^\ast A_e P_s U^\ast .
$$

Substitute $Q_v=K_v P_v U^\ast$ and cancel the invertible outside factors. This leaves $K_t^\ast B_e K_s=A_e$, as required. $\square$

The fixed choice at each vertex matters. If the ends of each occurrence could change coordinates independently, any unitary edge matrix $A_e$ could be made into any other unitary $B_e$ just by multiplying at its target by $B_e A_e^\ast$. The comparison between different encounters would be lost.

For the related group-valued result, where reverse travel uses the inverse, see M. Cavaleri and A. Donno, “On cospectrality of gain graphs” (2022), Theorem 3.3. The out-and-back step above handles the adjoint convention.

### When a scalar reading suffices

For a complex two-by-two matrix $M$ write $\tau(M)=\operatorname{tr}(M)/2$. There are two questions. Can one compare two routes with the same endpoints? Can one compare two entire descriptions of a graph?

**Two routes.** Let $P,Q$ be their matrix products. Expanding the sum of squared absolute values of the entries of $P-Q$ gives

$$
\frac{1}{2}\lVert P-Q\rVert_F^2
=\tau(P^\ast P)+\tau(Q^\ast Q)-2\operatorname{Re}\tau(Q^\ast P).
$$

Each term on the right comes from a closed walk. If both products are unitary, the first two terms each equal one. Thus $P=Q$ exactly when $\tau(Q^\ast P)=1$. Outside that case the two self-comparisons in the formula matter.

**A family of matrices.** Two indexed families of complex two-by-two matrices are related by a single unitary conjugation exactly when they have the same complex $\tau$ on all corresponding products of one, two and three letters. A letter is a family member or its adjoint. Order matters and repetitions are allowed.

**Proof.** Unitary conjugation preserves all these traces. For the converse, replace each $M$ by its two Hermitian parts $(M+M^\ast)/2$ and $(M-M^\ast)/(2i)$. Multilinearity gives equality of the corresponding traces through length three for this enlarged Hermitian family.

Every Hermitian two-by-two matrix is uniquely $aI+S(v)$, where $a$ is real, $v=(x,y,z)$ is real and

```math
S(v)=\begin{pmatrix}z&x-iy\\ x+iy&-z\end{pmatrix}.
```

The single readings give $a$. Subtracting these scalar parts leaves the corresponding product readings of the traceless matrices. Direct multiplication gives

$$
S(v)S(w)=(v\cdot w)I+iS(v\times w).
$$

Hence the double readings give $v\cdot w$ and the triple readings give $i(v\times w)\cdot u$. The first data fix all inner products. The second fix the sign of every nonzero oriented volume.

Equal inner products make the correspondence of vectors a linear isometry on their spans. Indeed, any finite linear combination has the same squared length on both sides, so every linear relation is preserved. In dimension three a nonzero triple product forces the isometry to preserve orientation. In smaller dimension we can choose the action on the orthogonal complement to give an orientation-preserving extension.

To see why this rotation comes from one unitary, decompose it into plane reflections through the origin. Reflect the image of a basis vector onto that vector using the plane perpendicular to their difference, skipping the reflection if they coincide. Continue in the orthogonal complement of the fixed vectors. The total number of reflections is even because the determinant is positive. For a unit normal $n$, the product formula shows that $S(n)$ is unitary and

$$
S(n)S(v)S(n)^\ast=S\big(2(n\cdot v)n-v\big).
$$

This action on $v$ is the negative of the plane reflection. The minus signs cancel in pairs. The product of the corresponding unitaries therefore implements the rotation on every vector at once. Adding back the scalar parts and recombining the Hermitian parts proves the assertion. $\square$

The third reading has a visible role. Reflect three orthonormal vectors in a plane and take their matrices $S(v)$. All individual and pair readings are unchanged, while the ordered triple reading changes sign.

**The graph.** Under the reachability assumption above, in size two it suffices that $\tau(A(c))=\tau(B(c))$ for every closed walk based at $o$. Apply the family result to the matrices of these walks. Adjoint means reversing a walk, and any ordered product is again the product of a based closed walk by concatenating in the appropriate order. The common unitary then gives the vertex coordinate changes by the preceding theorem. Conversely, these changes preserve every such reading. The length bound of three concerns products of family members. A single member may already describe a walk of arbitrary length.

For the classical trace invariants of two-by-two matrices, see H. Kraft and C. Procesi, *Classical Invariant Theory*, the discussion of simultaneous conjugation.

### A sign fixed by the spectrum

A single return along the same path gives a positive semidefinite matrix $P^\ast P$. More generally, consider any nonzero positive semidefinite Hermitian matrix $H$ of size $n$ and rank $r$. Its spectrum is independent of the choice of orthonormal coordinates. How much does its rank alone tell us about that spectrum?

**Theorem.** If $2r\lt n$, the third central moment of the eigenvalues, counted with multiplicity, is strictly positive. Equivalently,

$$
\operatorname{tr}\left(\left(H-\frac{\operatorname{tr} H}{n}I\right)^3\right)>0.
$$

**Proof.** By the spectral theorem the eigenvalues $v_1,\ldots,v_n$ are nonnegative, with exactly $r$ positive. Set $a=\sum_i v_i$, $b=\sum_i v_i^2$ and $c=\sum_i v_i^3$. Both $a$ and $b$ are positive. Cauchy-Schwarz on the positive entries gives $a^2\le rb$. Applied to the vectors with entries $\sqrt{v_i}$ and $v_i^{3/2}$, it gives $b^2\le ac$. Thus $nb\gt 2a^2$ and

$$
a(n^2c-3nab+2a^3)
\ \ge\ n^2b^2-3na^2b+2a^4
=(nb-a^2)(nb-2a^2)>0.
$$

Expanding the centered cubes gives

$$
\sum_i(v_i-a/n)^3=\frac{n^2c-3nab+2a^3}{n^2}>0.
$$

Dividing by $n$ gives the third central moment. At the boundary $2r=n$, equal numbers of zeros and ones give opposite centered values in equal numbers, so the strict conclusion can fail. $\square$

For a more general skewness bound see D. J. Meer and E. R. Weeks, “Bounded distributions place limits on skewness and larger moments” (2024), doi:10.1371/journal.pone.0297862.

### Scope of the physical interpretation

The local histories recover an order up to the specified swaps. The closed walks recover a matrix description up to the specified coordinate changes. Both results depend on what the participants can distinguish and what their accounts retain. Establishing that a physical exchange supplies those data is a separate question. In particular, agreement of two transports is a statement about the model. Identifying it with agreement about the meaning of an event, or with a shared experience of that event, requires further evidence.

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
