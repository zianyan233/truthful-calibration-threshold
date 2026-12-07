import Mathlib

/-!
Finite certificates for binary sequential calibration. The atom probabilities along a
fixed transcript are real numbers. Indicator gates and row coefficients are retained
in the ordered subset expansion. The stopped binomial sums are evaluated over ℚ.
-/

namespace TruthfulCalibrationThreshold

open Finset
open scoped BigOperators

/-- The last marked position is m. Earlier positions may be marked or retained. -/
def rows (s : Finset ℕ) (retained marked switch suffix : ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, (switch m *
    (∑ J ∈ (s.filter (· < m)).powerset,
      (∏ i ∈ J, marked i) * ∏ i ∈ (s.filter (· < m)) \ J, retained i)) *
    ∏ i ∈ s.filter (m < ·), suffix i

private theorem expandRows (s : Finset ℕ) (r b d p : ℕ → ℝ)
    (h : ∀ i, b i + r i = p i + d i) :
    rows s r b d p = (∏ i ∈ s, (p i + d i)) - ∏ i ∈ s, p i := by
  unfold rows
  simp_rw [← Finset.prod_add, h]
  linarith only [Finset.prod_add_ordered (f := p) (g := d) s]

/-- Both signed laws of the certificate, coordinate by coordinate at any horizon. -/
theorem transcriptIdentities (s : Finset ℕ) (P B C : ℕ → ℝ) (a : ℝ) :
    rows s (fun i => P i - a * C i) (fun i => a * B i)
        (fun i => a * (B i - C i)) P =
      (∏ i ∈ s, (P i + a * (B i - C i))) - ∏ i ∈ s, P i ∧
    rows s P (fun i => a * B i) (fun i => a * B i) P =
      (∏ i ∈ s, (P i + a * B i)) - ∏ i ∈ s, P i := by
  constructor <;> apply expandRows <;> intro i <;> ring

/-- Multiplying by the predictable switch probability retains the required
subprobability at each unmarked prefix position. -/
theorem gatedPrefix (s : Finset ℕ) (pu pv : ℕ → ℝ) (a : ℝ)
    (hp : ∀ i ∈ s, pu i ≠ 0) :
    (∏ i ∈ s, pu i) * (∏ i ∈ s, (1 - a * pv i / pu i)) =
    ∏ i ∈ s, (pu i - a * pv i) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  field_simp [hp i hi]

theorem totalWeight (T : ℕ) (a : ℝ) :
    rows (range T) (fun _ => 1) (fun _ => a) (fun _ => a) (fun _ => 1) =
      (1 + a)^T - 1 := by
  simpa using (expandRows (range T) (fun _ => 1) (fun _ => a)
    (fun _ => a) (fun _ => 1) (fun _ => add_comm a 1))

/-- Summation of the gain inequality for a collection of product experiments. -/
theorem sumGainLe {ι : Type*} (s : Finset ι) (w g bound : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, g i ≤ bound i) :
    ∑ i ∈ s, w i * g i ≤ ∑ i ∈ s, w i * bound i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (hw i hi)

theorem multiplicativeRow {honest strategic α : ℝ} (hα : 0 < α)
    (h : honest ≤ α * strategic) :
    honest - strategic ≤ (1 - 1 / α) * honest := by
  have := (div_le_iff₀ hα).2 (by linarith only [h] : honest ≤ strategic * α)
  linarith [show (1 / α) * honest = honest / α by ring]

/-- Integrating the two signed-measure identities against a loss yields both
finite inequalities, once each row satisfies the stated online comparisons. -/
theorem finiteGainBounds {ι : Type*} (s : Finset ι) (w honest strategic : ι → ℝ)
    (a A α offline base calibrated : ℝ) (T : ℕ) (hα : 0 < α)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : ∀ i ∈ s, honest i - strategic i ≤ A)
    (hm : ∀ i ∈ s, honest i ≤ α * strategic i)
    (mass : ∑ i ∈ s, w i = (1+a)^T - 1)
    (signed : offline - base = ∑ i ∈ s, w i * (honest i - strategic i))
    (envelope : ∑ i ∈ s, w i * honest i = (1+a)^T * calibrated - base) :
    offline - base ≤ ((1+a)^T - 1) * A ∧
    offline - base ≤ (1 - 1/α) * ((1+a)^T * calibrated - base) := by
  rw [signed]
  constructor
  · exact (sumGainLe s w _ (fun _ => A) hw hA).trans_eq (by rw [← sum_mul, mass])
  · have hm' := sumGainLe s w _ _ hw (fun i hi => multiplicativeRow hα (hm i hi))
    calc
      _ ≤ _ := hm'
      _ = (1 - 1/α) * ∑ i ∈ s, w i * honest i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [envelope]

/-- A loss with the endpoint witness's offline gap and unit advantage forces
the reciprocal coefficient in every proposed universal inequality. -/
theorem sharpCoefficient {q c : ℝ} {T : ℕ} (hq : 0 < q) (hT : T ≠ 0)
    (gapBound : c * ((1+q)^T - 1) ≤ 1) :
    c ≤ ((1+q)^T - 1)⁻¹ := by
  have h : 1 < (1+q)^T := one_lt_pow₀ (by linarith) hT
  simpa [one_div] using (le_div_iff₀ (sub_pos.mpr h)).2 gapBound

noncomputable def factor (q r y : ℝ) := 1 + (r - y) / (1 - min r q)

theorem factorProperties {q r : ℝ} (hq : q < 1) (hr : 0 ≤ r) :
    0 ≤ factor q r 0 ∧ 0 ≤ factor q r 1 ∧
    (1 - r) * factor q r 0 + r * factor q r 1 = 1 := by
  have hd : 0 < 1 - min r q := by linarith [min_le_right r q]
  unfold factor
  constructor
  · simp only [sub_zero]
    positivity
  constructor
  · have h : -(1:ℝ) ≤ (r-1) / (1-min r q) :=
      (le_div_iff₀ hd).2 (by linarith [min_le_left r q])
    linarith
  · field_simp
    ring

/-- A finite conditional forecast tree. The children describe the laws after
outcomes zero and one. Complete trees of depth T encode all joint laws at T. -/
inductive ForecastTree where
  | leaf
  | node (mean : Set.Icc (0:ℝ) 1) (zero one : ForecastTree)

noncomputable def honestProductMean (q : ℝ) : ForecastTree → ℝ
  | .leaf => 1
  | .node r zero one =>
      (1-r.val) * factor q r.val 0 * honestProductMean q zero +
      r.val * factor q r.val 1 * honestProductMean q one

theorem truthfulProduct (q : ℝ) (hq : q < 1) (tree : ForecastTree) :
    honestProductMean q tree = 1 := by
  induction tree with
  | leaf => rfl
  | node r zero one ih₀ ih₁ =>
    simpa [honestProductMean, ih₀, ih₁] using (factorProperties hq r.property.1).2.2

/-- Truthful acceptance probability with k more required zeros and a flag
specifying whether at least one outcome one is still required. -/
noncomputable def honestAcceptance (q : ℝ) : ForecastTree → ℕ → Bool → ℝ
  | .leaf, k, needOne => if k = 0 ∧ needOne = false then 1 else 0
  | .node r zero one, k, needOne =>
      if r.val = q then (1-q) * honestAcceptance q zero (k-1) needOne
      else if r.val = 1 then honestAcceptance q one k false else 0

theorem honestAcceptanceBound {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (tree : ForecastTree) (k : ℕ) (needOne : Bool) :
    honestAcceptance q tree k needOne ≤ (1-q)^k := by
  have hp : 0 ≤ 1-q := (sub_pos.mpr hq₁).le
  induction tree generalizing k needOne with
  | leaf =>
    simp only [honestAcceptance]
    split_ifs with h
    · simp [h.1]
    · positivity
  | node r zero one ih₀ ih₁ =>
    simp only [honestAcceptance]
    split_ifs
    · calc
        _ ≤ (1-q) * (1-q)^(k-1) := mul_le_mul_of_nonneg_left (ih₀ _ _) hp
        _ ≤ _ := by cases k <;> simp [pow_succ, mul_comm, hq₀]
    · apply ih₁
    · positivity

theorem endpointFactors {q : ℝ} (hq : q < 1) :
    factor q q 1 = 0 ∧ factor q 1 1 = 1 := by
  simp [factor, min_eq_right_of_lt hq]
  field_simp [(sub_pos.mpr hq).ne']
  ring

/-- U has one-step factor mean 1+a; both calibrated laws have mean 1. -/
theorem endpointMeans {q a : ℝ} (hq : q < 1) (hq₀ : 0 ≤ q) (ha : 0 ≤ a) :
    (1-q) * factor q q 0 + (q-a) * factor q q 1 + a * factor q 1 1 = 1+a ∧
    ((1-q) * factor q q 0 + q * factor q q 1 + a * factor q 1 1) / (1+a) = 1 := by
  obtain ⟨_, _, h⟩ := factorProperties hq hq₀
  obtain ⟨hc, hb⟩ := endpointFactors hq
  rw [hc, hb]
  rw [hc] at h
  constructor
  · linarith
  · apply (div_eq_iff (by linarith : 1+a ≠ 0)).2
    linarith

theorem shiftedDual (a b : ℝ) (T : ℕ) (hb : 0 < b) :
    let honest := b + 1
    let strategic := b
    let offline := b + (1 + a)^T
    let α := honest / strategic
    offline - honest = ((1+a)^T - 1) * (honest - strategic) ∧
    offline - honest = (1 - 1 / α) * ((1+a)^T * honest - honest) := by
  dsimp
  constructor
  · ring
  · have hb₁ : b + 1 ≠ 0 := by linarith
    field_simp
    ring

theorem fourRoundCoefficient :
    (((1 + (1:ℚ)/2)^4 - 1)⁻¹ = 16/65) ∧
    ((1 - (1:ℚ)/2)^3 / ((1/2)*4) = 1/16) ∧ (16/65 : ℚ) > 1/16 := by
  norm_num

theorem exactWitnessRisks {q b : ℝ} (hq : q < 1) (T : ℕ) (hT : 0 < T) :
    b + (factor q 1 1)^T = b+1 ∧ b + (factor q q 1)^T = b := by
  obtain ⟨hc, hb⟩ := endpointFactors hq
  simp [hc, hb, Nat.ne_of_gt hT]

theorem rationalWeights :
    (1 + (1:ℚ)/2)^5 - 1 = 211/32 ∧
    (1 + (1:ℚ)/7)^5 - 1 = 15961/16807 ∧
    (1 + (1:ℚ)/4)^5 - 1 = 2101/1024 ∧
    (1 + (1:ℚ)/5)^5 - 1 = 4651/3125 ∧
    (1 + (2:ℚ)/3)^5 - 1 = 2882/243 ∧
    ((2:ℚ)/3 + 1) / (2/3) = 5/2 := by norm_num

/-- Stop using the offline law after the kth zero in the observed word. -/
def tensor {ι : Type*} (p : ι → ℝ) (w : List ι) := (w.map p).prod

def stopped {ι : Type*} (p u : ι → ℝ) (zero : ι → Bool) : ℕ → List ι → ℝ
  | 0, w => tensor p w
  | _+1, [] => 1
  | k+1, x :: xs => u x * stopped p u zero (if zero x then k else k+1) xs

/-- Prefix expansion: the current switch row has a truthful suffix. -/
def stoppedRows {ι : Type*} (p u d : ι → ℝ) (zero : ι → Bool) : ℕ → List ι → ℝ
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, x :: xs => d x * tensor p xs +
      u x * stoppedRows p u d zero (if zero x then k else k+1) xs

theorem stoppedIdentity {ι : Type*} (p u d : ι → ℝ) (zero : ι → Bool)
    (h : ∀ x, u x = p x + d x) (w : List ι) (k : ℕ) :
    stoppedRows p u d zero k w = stopped p u zero k w - tensor p w := by
  induction w generalizing k with
  | nil => cases k <;> simp [stoppedRows, stopped, tensor]
  | cons x xs ih =>
    cases k with
    | zero => simp [stoppedRows, stopped]
    | succ k =>
      simp only [stoppedRows, stopped, ih]
      simp only [tensor, List.map_cons, List.prod_cons]
      rw [h x]
      ring

/-- A bounded score changes by at most the mass of the exceptional coupled paths. -/
theorem couplingBound {ι : Type*} [DecidableEq ι] (s bad : Finset ι)
    (w before after : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hb : ∀ i ∈ s, before i ≤ 1) (ha : ∀ i ∈ s, 0 ≤ after i)
    (agree : ∀ i ∈ s, i ∉ bad → before i = after i) :
    ∑ i ∈ s, w i * (before i - after i) ≤ ∑ i ∈ s, if i ∈ bad then w i else 0 := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : i ∈ bad
  · simp only [if_pos h]
    exact mul_le_of_le_one_right (hw i hi) (by linarith [hb i hi, ha i hi])
  · simp [h, agree i hi h]

def binTerm (q : ℚ) (m j : ℕ) : ℚ := (m.choose j : ℚ) * q^(m-j)

def prefixes (q : ℚ) (m k : ℕ) : ℚ := ∑ j ∈ range k, binTerm q m j

def weight (q : ℚ) (T k : ℕ) : ℚ := q * ∑ m ∈ range T, prefixes q m k

private theorem binStep (q : ℚ) (m j : ℕ) :
    binTerm q (m+1) (j+1) = binTerm q m j + q * binTerm q m (j+1) := by
  simp only [binTerm, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : j < m
  · rw [show m-j = (m-(j+1))+1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j+1)]
    simp

private theorem prefixesStep (q : ℚ) (m k : ℕ) :
    prefixes q (m+1) (k+1) = q * prefixes q m (k+1) + prefixes q m k := by
  unfold prefixes
  rw [sum_range_succ', sum_range_succ' (fun j => binTerm q m j)]
  simp_rw [binStep]
  rw [sum_add_distrib, ← mul_sum]
  simp [binTerm, pow_succ]
  ring

private theorem prefixesFirst (q : ℚ) (k : ℕ) : prefixes q 0 (k+1) = 1 := by
  simp [prefixes, sum_range_succ', binTerm]

theorem weightStep (q : ℚ) (T k : ℕ) :
    weight q (T+1) (k+1) = q + q * weight q T (k+1) + weight q T k := by
  unfold weight
  rw [sum_range_succ']
  simp_rw [prefixesStep]
  rw [sum_add_distrib, ← mul_sum, prefixesFirst]
  ring

/-- Finite geometric upper bound for every stopping level, including k=0. -/
theorem weightBound {q : ℚ} (hq₀ : 0 ≤ q) (hq : q < 1) (T k : ℕ) :
    weight q T k ≤ ((1-q)⁻¹)^k - 1 := by
  have hp : 0 < 1-q := sub_pos.mpr hq
  have hinv : 1 ≤ (1-q)⁻¹ := (one_le_inv₀ hp).2 (by linarith)
  induction T generalizing k with
  | zero => simpa [weight] using (sub_nonneg.mpr (one_le_pow₀ hinv) :
        0 ≤ ((1-q)⁻¹)^k - 1)
  | succ T ih =>
    cases k with
    | zero => simp [weight, prefixes]
    | succ k =>
      rw [weightStep]
      calc
        _ ≤ q + q * (((1-q)⁻¹)^(k+1)-1) + (((1-q)⁻¹)^k-1) := by
          gcongr <;> apply ih
        _ = _ := by rw [pow_succ]; field_simp; ring

/-- Combine the stopped signed rows and the exceptional probability. Here w
is indexed by the surviving marked prefixes of the certificate. -/
theorem stoppedUpper {ι : Type*} (s : Finset ι) (w gain : ι → ℝ)
    (offline stoppedRisk base tail β : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, gain i ≤ β) (hc : offline - stoppedRisk ≤ tail)
    (hs : stoppedRisk - base = ∑ i ∈ s, w i * gain i) :
    offline - base ≤ tail + β * ∑ i ∈ s, w i := by
  have h := sumGainLe s w gain (fun _ => β) hw hg
  rw [← Finset.sum_mul] at h
  linarith [mul_comm β (∑ i ∈ s, w i)]

def tailProb (q : ℚ) (n k : ℕ) : ℚ :=
  ∑ j ∈ range (n+1), if k ≤ j then binTerm q n j * (1-q)^j else 0

/-- A prefix is indexed by its set of zero positions. The last outcome is
sampled separately, so stopping after the last position incurs no tail cost. -/
def outcomeAt {n : ℕ} (Z : Finset ℕ) (last : Bool) (i : Fin (n+1)) : Bool :=
  if i.val = n then last else decide (i.val ∉ Z)

def offlinePath {n : ℕ} (Z : Finset ℕ) (last : Bool) (i : Fin (n+1)) : Bool × Bool :=
  (outcomeAt Z last i, outcomeAt Z last i)

def stoppedPath {n : ℕ} (k : ℕ) (Z : Finset ℕ) (last : Bool)
    (i : Fin (n+1)) : Bool × Bool :=
  let y := outcomeAt Z last i
  (if (Z.filter (· < i.val)).card < k then y else false, y)

theorem pathsAgree {n k : ℕ} {Z : Finset ℕ} (h : Z.card < k) (last : Bool) :
    @stoppedPath n k Z last = offlinePath Z last := by
  funext i
  have hi : (Z.filter (· < i.val)).card < k :=
    lt_of_le_of_lt (card_le_card (filter_subset _ _)) h
  simp [stoppedPath, offlinePath, hi]

def binomialWordMass (q : ℚ) (n j : ℕ) := q^(n-j) * (1-q)^j

theorem tailAsPrefixMass (q : ℚ) (n k : ℕ) :
    (∑ Z ∈ (range n).powerset,
      if k ≤ Z.card then binomialWordMass q n Z.card else 0) = tailProb q n k := by
  rw [sum_powerset_apply_card (fun j => if k ≤ j then binomialWordMass q n j else 0)]
  simp only [card_range, nsmul_eq_mul, tailProb]
  apply sum_congr rfl
  intro j _
  by_cases hj : k ≤ j
  · simp [hj, binTerm, binomialWordMass, mul_assoc]
  · simp [hj]

/-- E_{U^(n+1)} L - E_{V_k} L ≤ Pr[Bin(n,1-q) ≥ k], for all bounded
rational losses, by an explicit common-outcome coupling. -/
theorem binomialCoupling {q : ℚ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n k : ℕ)
    (L : (Fin (n+1) → Bool × Bool) → ℚ) (hL : ∀ w, 0 ≤ L w ∧ L w ≤ 1) :
    let diff := fun Z b => L (offlinePath Z b) - L (stoppedPath k Z b)
    (∑ Z ∈ (range n).powerset, binomialWordMass q n Z.card *
      ((1-q) * diff Z false + q * diff Z true)) ≤ tailProb q n k := by
  dsimp only
  rw [← tailAsPrefixMass]
  apply sum_le_sum
  intro Z _
  split_ifs with h
  · have hp : 0 ≤ 1-q := sub_nonneg.mpr hq₁
    apply mul_le_of_le_one_right (by unfold binomialWordMass; positivity)
    calc
      _ ≤ (1-q) * 1 + q * 1 := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ hp
          linarith [(hL (offlinePath Z false)).2, (hL (stoppedPath k Z false)).1]
        · apply mul_le_mul_of_nonneg_left _ hq₀
          linarith [(hL (offlinePath Z true)).2, (hL (stoppedPath k Z true)).1]
      _ = _ := by ring
  · simp [pathsAgree (lt_of_not_ge h)]

def upper (q β : ℚ) (T k : ℕ) := tailProb q (T-1) k + β * weight q T k

def testGap (q : ℚ) (T l : ℕ) :=
  if l ≤ T then tailProb q T l - (1-q)^T else 0

/-- The lower witness accepts a zero set of size at least l, excluding the
all-zero path. Grouping these paths by cardinality gives its offline gap. -/
theorem boundedTestGap (q : ℚ) (T l : ℕ) :
    (∑ Z ∈ (range T).powerset,
      if l ≤ Z.card ∧ Z.card < T then binomialWordMass q T Z.card else 0) =
    testGap q T l := by
  rw [sum_powerset_apply_card (fun j =>
    if l ≤ j ∧ j < T then binomialWordMass q T j else 0), card_range, sum_range_succ]
  simp only [lt_irrefl, and_false, if_false, nsmul_eq_mul]
  by_cases hl : l ≤ T
  · simp [testGap, hl, tailProb, sum_range_succ, binTerm]
    apply sum_congr rfl
    intro j hj
    have hjT := mem_range.mp hj
    by_cases h : l ≤ j <;> simp [h, hjT, binomialWordMass, mul_assoc]
  · simp [testGap, hl]
    apply sum_eq_zero
    intro j hj
    have hjT := mem_range.mp hj
    simp [show ¬ l ≤ j by omega]

/-- The exact minimum, with all feasible stopping levels checked by the kernel. -/
theorem stoppedEight :
    let q : ℚ := 1/2
    let β := (1-q)^5
    β = 1/32 ∧ testGap q 8 5 = 23/64 ∧ upper q β 8 6 = 6113/8192 ∧
    testGap q 8 5 ≤ upper q β 8 6 ∧ upper q β 8 6 < 1 ∧
    ∀ k : Fin 9, upper q β 8 6 ≤ upper q β 8 k := by decide +kernel

theorem stoppedNine :
    let q : ℚ := 1/3
    let β := (1-q)^7
    β = 128/2187 ∧ testGap q 9 7 = 256/729 ∧ upper q β 9 9 = 31035008/43046721 ∧
    testGap q 9 7 ≤ upper q β 9 9 ∧ upper q β 9 9 < 1 ∧
    ∀ k : Fin 10, upper q β 9 9 ≤ upper q β 9 k := by decide +kernel

#print axioms transcriptIdentities
#print axioms gatedPrefix
#print axioms totalWeight
#print axioms sumGainLe
#print axioms multiplicativeRow
#print axioms finiteGainBounds
#print axioms sharpCoefficient
#print axioms factorProperties
#print axioms truthfulProduct
#print axioms honestAcceptanceBound
#print axioms endpointFactors
#print axioms endpointMeans
#print axioms shiftedDual
#print axioms fourRoundCoefficient
#print axioms exactWitnessRisks
#print axioms rationalWeights
#print axioms stoppedIdentity
#print axioms couplingBound
#print axioms weightStep
#print axioms weightBound
#print axioms stoppedUpper
#print axioms pathsAgree
#print axioms tailAsPrefixMass
#print axioms binomialCoupling
#print axioms boundedTestGap
#print axioms stoppedEight
#print axioms stoppedNine

end TruthfulCalibrationThreshold
