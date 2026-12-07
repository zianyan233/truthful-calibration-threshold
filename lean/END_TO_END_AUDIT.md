# End-to-end audit for Paper 15

The Lean development proves the exponent characterization in both incentive models, the two finite certificate inequalities, and the optimal coefficient for the endpoint test. The statements quantify over losses and probability laws. In particular, the converse assumes completeness, soundness and the restricted incentive condition. The finite inequalities used in its proof are themselves theorems in the file. All symbol names below are in the `Calibration` namespace. [Lean source](EndToEnd.lean) · [Paper](../paper/main.tex)

## Coverage of the paper’s numbered results

| Paper result | Lean declarations | Coverage |
|---|---|---|
| Theorem 1, exponent characterization | `raw_exponent_characterization`, `raw_additive_characterization` | Each proves both equivalences, with a joint probability table at every horizon in the bounded assertion and independent Bernoulli outcomes at all sufficiently large horizons in the unrestricted-range assertion. Both use the same prescribed nonnegative sequence. |
| Theorem 2, finite certificate | `finite_advantage_bound`, `finite_product_advantage`, `finite_factor_bound`, `exact_endpoint` | The additive inequality holds for the supremum of gains on the two reports and hence for the full product advantage. The multiplicative bound uses actual offline expectations under the calibrated envelope and the base law. The endpoint witness attains both bounds for every positive horizon, every feasible positive shift in the law, and every prescribed factor greater than one. |
| Corollary 3, sharp coefficient | `sharp_test_laws`, `sharp_universal`, `witness_advantage`, `four_round_example` | The endpoint laws have the displayed two-atom expectations. An `IsGreatest` statement gives the largest universally valid coefficient, exactly `((1+q)^T-1)⁻¹`. The example checks 16/65 and the earlier 1/16 at T = 4 and q = 1/2. |
| Lemma 4, truthful smooth error above threshold | No corresponding theorem for the paper’s smooth error. `score_joint` and `positive_joint_tables` prove the incentive guarantee in Theorem 1 by another construction. | The concentration inequality for the Lipschitz supremum, including its variance factor and Q/32 exponent, is unformalized. The new construction is given below. |
| Theorem 5, stopped bounds and Gaussian transition | No corresponding theorem in `EndToEnd.lean`. The earlier file has `TruthfulCalibrationThreshold.honestAcceptanceBound`, `binomialCoupling`, `stoppedUpper`, `weightBound`, `stoppedEight` and `stoppedNine`. | The separate fixed-pair optimization over bounded scores, its full binomial sandwich, and its normal limit are unformalized end to end. The earlier file contains component identities and finite checks. [Earlier certificates](TruthfulCalibrationThreshold.lean) |

## Raw definitions and their interpretation

| Object | Definition and checked connection |
|---|---|
| Transcript and mechanism | `Report` is the closed real interval [0,1], `Atom` is a report paired with a Boolean outcome, and `Word Atom T` is `Fin T → Atom`. A `Loss T` carries a Borel-measurable, nonnegative real payoff. `Family` indexes these losses by the horizon. `Bounded` supplies the upper bound of one. Zero rounds are included for recursion. Sharpness assumes positive T. |
| Offline sampling | `Law` is a Mathlib probability measure on the full transcript atom space. `offline` is the nonnegative integral under `Measure.pi` of T independent pairs. The expectation takes values in the extended nonnegative reals, so completeness and soundness also make sense for an unbounded loss with infinite expectation. |
| Calibration and limits | `moment` and `Calibrated` test the residual Y−R on rational lower half-lines. `calibrated_iff_conditional` proves equivalence to R = E[Y ∣ σ(R)] almost surely, using the signed measure `discrepancy`. `Complete` is convergence to zero for each calibrated law. `sound_iff_liminf` identifies `Sound` with a strictly positive lower limit for each miscalibrated law. |
| Joint online experiment | `JointLaw T` assigns nonnegative masses summing to one to the Boolean words of length T. A `Tree T` gives a report before the next outcome and a continuation for each observed bit. `transcript` evaluates such a deterministic strategy on a word. `expected` sums its payoff against the joint table. |
| Truth at a history | `IsTruth` requires the mass of a prefix times its report to equal the mass of its one-child. At a positive-mass prefix this is the conditional Bernoulli mean. At a null prefix both masses vanish. `exists_truth` constructs a truthful tree for every joint table. `weighted_risk` and `expected_eq_risk` prove the chain rule linking expectations to `risk`. |
| Product experiments and incentives | `independent` takes the product of the Bernoulli masses in a fixed vector. `independent_truth` proves that `productTree` reports its conditional means. `Uses` restricts every report in a strategy to the prescribed pair. `TableFactor`, `TablePairFactor`, `TableSlack`, and `TablePairSlack` use the actual table expectations. The multiplicative definition is an inequality of costs and includes zero strategic cost. `pairAdv` and `productAdv` take suprema of positive gains in the extended nonnegative reals. |
| Test laws | `Ptest`, `Utest`, and `Ktest` are explicit finite probability measures. `point` gives the one-step experiment for any report and Bernoulli mean, including the paper’s B and C. `Feasible` gives the two coordinate inequalities on P−aC. `Atomic.offline_eq` and `Atomic.real_offline` identify the finite computations with the product-measure integral and justify using real-valued gaps for these laws. |
| Rate | `Sublinear h` is ordinary real convergence of h(T)/T to zero along the natural numbers. The converse needs u interior and v distinct from u. This includes every prescribed pair of distinct interior reports in the paper. |

## Finite certificate and matching witness

The proof of `finite_comparison` minimizes over the two reports by backward recursion. `optimal_uses` and `optimal_risk` exhibit a deterministic admissible strategy with the computed cost. The marked-subset sum weights each nonempty subset J by a to the power |J|. Its total weight is `marked_const` at one. Its truthful part gives the calibrated envelope by `marked_honest`. The continuation comparison and the row that switches the first report give the inequality by induction. This argument proves the bounds without a separate randomized gate construction. The particular gate and signed-row identities in equations (4)–(6) are not all reproduced in this file.

The endpoint loss `witness` implements equation (7). `witness_truth` gives truthful expected cost b+1 under every conditional-mean tree. `witness_floor` bounds every strategic cost below by b, and `witness_attained` realizes b by reporting q on an all-ones product path. `exact_witness_factor` proves that (b+1)/b is the least valid factor even for the two-report comparisons. `endpoint_offline` gives the three offline expectations. These facts yield the equality and universal optimality statements.

The sharpness quantifier is per horizon. For every specified positive horizon, `sharp_complete_family` inserts the attaining witness into a complete and sound family while retaining the prescribed joint-law factor at every horizon. `bounded_sharp_family` also imposes the range [0,1] and proves that the positive rescaling multiplies the gap and advantage by the same constant.

## The exponent proof

The explicit family `score` enumerates rational thresholds and rational stakes, clipping each stake to [−1/2,1/2]. Its one-round bet is 1+s·1{R≤z}(Y−R). At horizon T, let P be the sum of the first T test products and b = 1/(T+1). The loss is

```text
(b + min(1, exp(−h(T)) · b² · P)) / 2.
```

Under truthful play each product has expectation one, including under dependent outcomes. The score has a deterministic floor b/2, and the excess truthful expectation is at most exp(−h(T))·b/2. For calibrated iid data, the expected score is at most 1/(T+1). These are the bounds in `pool_honest`, `score_joint`, `pool_calibrated` and `score_complete`.

For a miscalibrated law, `detects` selects a rational test for which the nonnegative factor 1−s·1{R≤z}(Y−R)+2s² has mean strictly below one. Its product with the one-round bet is at least one. Once the test is included, `dual_lower` bounds the loss from below on every transcript. Independence gives exponential decay for the expectation of the product of the selected factors. `scaled_decay` absorbs the sublinear exponent and quadratic normalization. `score_sound` obtains an eventual expected loss of at least 1/4.

For the converse, `linear_obstruction` chooses a fixed feasible a for each candidate linear rate c. The laws remain fixed while T tends to infinity. `calibrated_P`, `calibrated_K`, and `miscalibrated_U` establish their statistical roles. The finite certificate bounds the gap when h(T) ≥ cT, contradicting its eventual positive lower bound on any such infinite subsequence. `impossible_on_nonsublinear` states the negation explicitly for both incentive models.

## Kernel verification

The standalone file imports `Mathlib`. The requested command ran from the repository root with warnings promoted to errors and exited with status 0. All 123 named theorem declarations in the file have a matching `#print axioms` command. For **each of the 123 declarations**, including every paper result marked proved above, the exact dependency list printed by Lean is

```text
[propext, Classical.choice, Quot.sound]
```

The log preserves the command, the fully qualified theorem name on each dependency line, the complete combined stdout/stderr, and the exit status. The source contains zero proof placeholders, custom axioms, or invocations of the two prohibited compiler-trust primitives. [Full verification log](end_to_end_verification.log)
