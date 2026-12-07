import Mathlib

/-! Sequential binary calibration. Online expectations are evaluated by conditioning on
the first outcome. Offline sampling uses the product of a Borel probability measure. -/

namespace Calibration
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

abbrev Report := Set.Icc (0 : ℝ) 1
abbrev Atom := Report × Bool
abbrev Word (α : Type) (n : ℕ) := Fin n → α
abbrev Pay (n : ℕ) := Word Atom n → ℝ

def bit (y : Bool) : ℝ := if y then 1 else 0

structure Loss (n : ℕ) where
  val : Pay n
  measurable : Measurable val
  nonneg : ∀ w, 0 ≤ val w

abbrev Family := (n : ℕ) → Loss n
abbrev Law := ProbabilityMeasure Atom

def offline (P : Law) {n} (L : Loss n) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (L.val w) ∂Measure.pi (fun _ : Fin n => (P : Measure Atom))

/-- Rational lower half-lines form a determining class for the calibration moment. -/
def moment (z : ℚ) (x : Atom) : ℝ := if x.1.val ≤ (z : ℝ) then bit x.2 - x.1.val else 0

def Calibrated (P : Law) := ∀ z, ∫ x, moment z x ∂(P : Measure Atom) = 0

def Complete (L : Family) := ∀ P, Calibrated P →
  Tendsto (fun n => offline P (L n)) atTop (𝓝 0)

def Sound (L : Family) := ∀ P, ¬ Calibrated P →
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ENNReal.ofReal ε ≤ offline P (L n)

def Bounded (L : Family) := ∀ n w, (L n).val w ≤ 1

/-- A deterministic predictable strategy gives the report at the root and a strategy after each bit.
The same binary tree of conditional means parametrizes a joint law by the chain rule. -/
def Tree : ℕ → Type
  | 0 => Unit
  | n+1 => Report × (Bool → Tree n)

def bern (p : Report) (f : Bool → ℝ) := (1-p.val) * f false + p.val * f true

def after {n} (L : Pay (n+1)) (r : Report) (y : Bool) : Pay n :=
  fun w => L (Fin.cons (r,y) w)

def risk : {n : ℕ} → Tree n → Tree n → Pay n → ℝ
  | 0, _, _, L => L Fin.elim0
  | _+1, p, s, L => bern p.1 fun y => risk (p.2 y) (s.2 y) (after L s.1 y)

def productTree : {n : ℕ} → Word Report n → Tree n
  | 0, _ => ()
  | _+1, p => (p 0, fun _ => productTree (Fin.tail p))

def Uses (u v : Report) : {n : ℕ} → Tree n → Prop
  | 0, _ => True
  | _+1, s => (s.1 = u ∨ s.1 = v) ∧ ∀ y, Uses u v (s.2 y)

def JointFactor {n} (L : Pay n) (α : ℝ) :=
  ∀ p s : Tree n, risk p p L ≤ α * risk p s L

def PairFactor {n} (L : Pay n) (u v : Report) (α : ℝ) :=
  ∀ (p : Word Report n) (s : Tree n), Uses u v (productTree p) → Uses u v s →
    risk (productTree p) (productTree p) L ≤ α * risk (productTree p) s L

def JointSlack {n} (L : Pay n) (β : ℝ) :=
  ∀ p s : Tree n, risk p p L - risk p s L ≤ β

def PairSlack {n} (L : Pay n) (u v : Report) (β : ℝ) :=
  ∀ (p : Word Report n) (s : Tree n), Uses u v (productTree p) → Uses u v s →
    risk (productTree p) (productTree p) L - risk (productTree p) s L ≤ β

theorem bern_mono (p : Report) {f g : Bool → ℝ} (h : ∀ y, f y ≤ g y) :
    bern p f ≤ bern p g := by
  unfold bern
  gcongr
  · exact sub_nonneg.mpr p.2.2
  · exact h _
  · exact p.2.1
  · exact h _

@[simp] theorem bern_const (p : Report) (a : ℝ) : bern p (fun _ => a) = a := by
  unfold bern
  ring

theorem risk_mono {n} (p s : Tree n) {L M : Pay n} (h : ∀ w, L w ≤ M w) :
    risk p s L ≤ risk p s M := by
  induction n with
  | zero => exact h _
  | succ n ih => exact bern_mono _ fun _ => ih _ _ fun _ => h _

@[simp] theorem risk_const {n} (p s : Tree n) (a : ℝ) : risk p s (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [risk]
    unfold after
    simp [ih]

theorem risk_add {n} (p s : Tree n) (L M : Pay n) :
    risk p s (fun w => L w + M w) = risk p s L + risk p s M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [risk]
    unfold after
    simp only [bern, ih]
    ring

theorem risk_smul {n} (p s : Tree n) (a : ℝ) (L : Pay n) :
    risk p s (fun w => a * L w) = a * risk p s L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [risk]
    unfold after
    simp only [bern, ih]
    ring

theorem risk_prod {n} (p : Tree n) (f : Atom → ℝ)
    (hf : ∀ r, bern r (fun y => f (r,y)) = 1) :
    risk p p (fun w => ∏ i, f (w i)) = 1 := by
  induction n with
  | zero => simp [risk]
  | succ n ih =>
    simp only [risk]
    unfold after
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      risk_smul, ih, mul_one, hf]

def iid (μ : (Atom → ℝ) → ℝ) : (n : ℕ) → Pay n → ℝ
  | 0, L => L Fin.elim0
  | n+1, L => μ fun x => iid μ n (after L x.1 x.2)

/-- A finite one-round law, with probabilities indexed by finitely many labels. -/
structure Atomic (ι : Type) [Fintype ι] where
  atom : ι → Atom
  mass : ι → ℝ
  pos : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def Atomic.mean {ι} [Fintype ι] (A : Atomic ι) (f : Atom → ℝ) :=
  ∑ i, A.mass i * f (A.atom i)

def Atomic.measure {ι} [Fintype ι] (A : Atomic ι) : Measure Atom :=
  ∑ i, ENNReal.ofReal (A.mass i) • Measure.dirac (A.atom i)

instance {ι} [Fintype ι] (A : Atomic ι) : IsProbabilityMeasure A.measure := by
  constructor
  simp [Atomic.measure, Measure.coe_finsetSum, ← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => A.pos i), A.total]

def Atomic.law {ι} [Fintype ι] (A : Atomic ι) : Law := ⟨A.measure, inferInstance⟩

theorem Atomic.integral {ι} [Fintype ι] (A : Atomic ι) (f : Atom → ℝ) :
    ∫ x, f x ∂A.measure = A.mean f := by
  unfold Atomic.measure Atomic.mean
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal, A.pos, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem iid_nonneg {μ : (Atom → ℝ) → ℝ} (hm : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ μ f)
    {n} (L : Pay n) (h : ∀ w, 0 ≤ L w) : 0 ≤ iid μ n L := by
  induction n with
  | zero => exact h _
  | succ n ih => exact hm _ fun _ => ih _ fun _ => h _

theorem Atomic.offline_eq {ι} [Fintype ι] (A : Atomic ι) {n} (L : Loss n) :
    offline A.law L = ENNReal.ofReal (iid A.mean n L.val) := by
  unfold offline
  change (∫⁻ w, ENNReal.ofReal (L.val w) ∂Measure.pi (fun _ : Fin n => A.measure)) = _
  induction n with
  | zero => simp [iid, Subsingleton.elim (α := Word Atom 0) _ Fin.elim0]
  | succ n ih =>
    let μ := fun _ : Fin (n+1) => A.measure
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
    rw [lintegral_prod]
    · change (∫⁻ x, ∫⁻ w, ENNReal.ofReal (L.val (Fin.cons x w))
          ∂Measure.pi (fun _ : Fin n => A.measure) ∂A.measure) = _
      simp only [Atomic.measure] at * -- the head draw is atomic
      rw [lintegral_finsetSum_measure]
      simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      unfold iid Atomic.mean
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro i _
        let M : Loss n := ⟨after L.val (A.atom i).1 (A.atom i).2,
          L.measurable.comp (by fun_prop (disch := measurability)), fun _ => L.nonneg _⟩
        rw [ENNReal.ofReal_mul (A.pos i)]
        exact congrArg (_ * ·) (ih M)
      · intro i _
        exact mul_nonneg (A.pos i) (iid_nonneg (fun _ h =>
          sum_nonneg fun j _ => mul_nonneg (A.pos j) (h _)) _ fun _ => L.nonneg _)
    · apply Measurable.aemeasurable
      apply ENNReal.measurable_ofReal.comp
      apply L.measurable.comp
      apply measurable_pi_lambda
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd

section Certificate
variable (u v : Report) (a : ℝ)

def point (r p : Report) (f : Atom → ℝ) := bern p fun y => f (r,y)
def base := point u u
def alternative (f : Atom → ℝ) := point u u f + a * (point v v f - point u v f)
def envelope (f : Atom → ℝ) := (point u u f + a * point v v f) / (1+a)

def Feasible := 0 ≤ a ∧ a * v.val ≤ u.val ∧ a * (1-v.val) ≤ 1-u.val

theorem alternative_mono (h : Feasible u v a) {f g : Atom → ℝ} (le : ∀ x, f x ≤ g x) :
    alternative u v a f ≤ alternative u v a g := by
  unfold alternative point bern
  obtain ⟨ha,h₁,h₀⟩ := h
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr (le (u,false))),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (le (u,true))),
    mul_nonneg (mul_nonneg ha v.2.1) (sub_nonneg.mpr (le (v,true))),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr v.2.2)) (sub_nonneg.mpr (le (v,false)))]

def flat (r : Report) (n : ℕ) : Word Report n := fun _ => r

def honest {n} (p : Word Report n) (L : Pay n) := risk (productTree p) (productTree p) L

theorem honest_cons {n} (r : Report) (p : Word Report n) (L : Pay (n+1)) :
    honest (Fin.cons r p) L = bern r fun y => honest p (after L r y) := by
  simp [honest, productTree, risk]

theorem honest_flat (n) (L : Pay n) : honest (flat u n) L = iid (base u) n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (bern u fun y => honest (flat u n) (after L u y)) = _
    simp only [ih]
    rfl

def best : {n : ℕ} → Word Report n → Pay n → ℝ
  | 0, _, L => L Fin.elim0
  | _+1, p, L =>
    let cost := fun r => bern (p 0) fun y => best (Fin.tail p) (after L r y)
    min (cost u) (cost v)

def optimal : {n : ℕ} → Word Report n → Pay n → Tree n
  | 0, _, _ => ()
  | _+1, p, L =>
    let cost := fun r => bern (p 0) fun y => best u v (Fin.tail p) (after L r y)
    let r := if cost u ≤ cost v then u else v
    (r, fun y => optimal (Fin.tail p) (after L r y))

theorem optimal_uses {n} (p : Word Report n) (L : Pay n) : Uses u v (optimal u v p L) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · change (if _ then u else v) = u ∨ _
      split <;> simp_all [optimal]
    · exact fun _ => ih _ _

theorem optimal_risk {n} (p : Word Report n) (L : Pay n) :
    risk (productTree p) (optimal u v p L) L = best u v p L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [optimal, productTree, risk, ih, best]
    split <;> rename_i h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm

/-- Sum over nonempty marked subsets with weight a to the number of marks.
Split by the first report, and treat a lone first mark separately. -/
def marked : (n : ℕ) → (Word Report n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, F => marked n (fun t => F (Fin.cons u t)) +
    a * marked n (fun t => F (Fin.cons v t)) + a * F (Fin.cons v (flat u n))

def InPair {n} (p : Word Report n) := ∀ i, p i = u ∨ p i = v

theorem pair_cons {n} {p : Word Report n} (hp : InPair u v p) {r} (hr : r = u ∨ r = v) :
    InPair u v (Fin.cons r p) := by
  intro i
  exact Fin.cases hr (fun j => hp j) i

theorem pair_uses {n} {p : Word Report n} (hp : InPair u v p) : Uses u v (productTree p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hp 0, fun _ => ih (fun i => hp i.succ)⟩

theorem marked_mono (ha : 0 ≤ a) {n} {f g : Word Report n → ℝ}
    (h : ∀ t, InPair u v t → f t ≤ g t) : marked u v a n f ≤ marked u v a n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [marked]
    exact add_le_add (add_le_add (ih fun _ ht => h _ (pair_cons _ _ ht (.inl rfl)))
      (mul_le_mul_of_nonneg_left (ih fun _ ht => h _ (pair_cons _ _ ht (.inr rfl))) ha))
      (mul_le_mul_of_nonneg_left (h _ (pair_cons _ _ (fun _ => .inl rfl) (.inr rfl))) ha)

theorem marked_const (n : ℕ) (c : ℝ) : marked u v a n (fun _ => c) = ((1+a)^n-1)*c := by
  induction n with
  | zero => simp [marked]
  | succ n ih => simp only [marked, ih, pow_succ]; ring

theorem marked_linear {n} (c d : ℝ) (f g : Word Report n → ℝ) :
    marked u v a n (fun t => c*f t + d*g t) =
      c*marked u v a n f + d*marked u v a n g := by
  induction n with
  | zero => simp [marked]
  | succ n ih => simp only [marked, ih]; ring

theorem marked_honest (ha : 0 ≤ a) (n) (L : Pay n) :
    marked u v a n (fun t => honest t L) + honest (flat u n) L =
    (1+a)^n * iid (envelope u v a) n L := by
  induction n with
  | zero => simp [marked, honest, risk, iid]
  | succ n ih =>
    let recur := fun (r : Report) (y : Bool) => ih (after L r y)
    change marked u v a (n+1) _ + (bern u fun y => honest (flat u n) (after L u y)) = _
    simp only [marked, honest_cons, bern, marked_linear, iid, envelope, point, pow_succ]
    field_simp [show 1+a ≠ 0 by linarith]
    have h₀ := recur u false
    have h₁ := recur u true
    have h₂ := recur v false
    have h₃ := recur v true
    linear_combination ((1-u.val)*h₀ + u.val*h₁ + a*(1-v.val)*h₂ + a*v.val*h₃)

def gain {n} (p : Word Report n) (L : Pay n) := honest p L - best u v p L

theorem best_step {n} (p : Word Report n) (r s : Report) (hs : s = u ∨ s = v)
    (L : Pay (n+1)) : best u v (Fin.cons r p) L ≤
      bern r fun y => best u v p (after L s y) := by
  simp only [best, Fin.cons_zero, Fin.tail_cons]
  rcases hs with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem best_le_honest {n} (p : Word Report n) (hp : InPair u v p) (L : Pay n) :
    best u v p L ≤ honest p L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [← Fin.cons_self_tail p]
    conv_rhs => rw [← Fin.cons_self_tail p]
    rw [honest_cons]
    exact (best_step _ _ _ _ _ (hp 0) _).trans (bern_mono _ fun _ =>
      ih _ (fun i => hp i.succ) _)

theorem gain_continue {n} (p : Word Report n) (r : Report) (hr : r = u ∨ r = v)
    (L : Pay (n+1)) : (bern r fun y => gain u v p (after L r y)) ≤
      gain u v (Fin.cons r p) L := by
  have h := best_step u v p r r hr L
  unfold gain
  rw [honest_cons]
  unfold bern at *
  linarith

/-- For a marked tail, the forecaster can continue with an optimal strategy on each
observed first bit. Nonnegative continuation gains allow thinning the truthful prefix
to U. The remaining row switches the first report and follows the all-u tail. -/
theorem finite_comparison (ha : Feasible u v a) (n : ℕ) (L : Pay n) :
    iid (alternative u v a) n L - iid (base u) n L ≤
      marked u v a n (fun t => gain u v t L) := by
  induction n with
  | zero => simp [iid, marked]
  | succ n ih =>
    let G := fun (x : Atom) => marked u v a n (fun t => gain u v t (after L x.1 x.2))
    let P := fun (x : Atom) => iid (base u) n (after L x.1 x.2)
    have hg (x : Atom) : 0 ≤ G x := by
      have h := marked_mono u v a ha.1 (n := n) (f := fun _ => 0)
        (g := fun t => gain u v t (after L x.1 x.2)) (fun t ht => sub_nonneg.mpr
          (best_le_honest _ _ t ht _))
      simpa [marked_const, G] using h
    have hU := alternative_mono u v a ha (f := fun x => iid (alternative u v a) n
      (after L x.1 x.2) - P x) (g := G) (fun x => ih (after L x.1 x.2))
    have cont (r : Report) (hr : r = u ∨ r = v) : point r r G ≤
        marked u v a n (fun t => gain u v (Fin.cons r t) L) := by
      change (1-r.val)*_ + r.val*_ ≤ _
      rw [← marked_linear]
      exact marked_mono _ _ _ ha.1 fun t _ => gain_continue _ _ t r hr L
    have sw : point v v P - point u v P ≤ gain u v (Fin.cons v (flat u n)) L := by
      have b := (best_step u v (flat u n) v u (.inl rfl) L).trans
        (bern_mono _ fun y => best_le_honest u v _ (fun _ => Or.inl rfl) (after L u y))
      change best u v (Fin.cons v (flat u n)) L ≤ bern v (fun y => honest (flat u n) (after L u y)) at b
      simp_rw [honest_flat] at b
      simpa only [gain, honest_cons, honest_flat, point, P, sub_le_sub_iff_left] using
        (sub_le_sub_left b (point v v P))
    have hc := bern_mono v (f := fun _ => 0) (g := fun y => G (u,y)) (fun _ => hg _)
    rw [bern_const] at hc
    change 0 ≤ point u v G at hc
    have eqn : iid (alternative u v a) (n+1) L - iid (base u) (n+1) L =
        alternative u v a (fun x => iid (alternative u v a) n (after L x.1 x.2) - P x) +
        a*(point v v P - point u v P) := by
      simp [iid, alternative, base, point, bern, P]
      ring
    rw [eqn, marked]
    rw [alternative] at hU ⊢
    rw [alternative] at hU
    linarith only [hU, cont u (.inl rfl), mul_le_mul_of_nonneg_left (cont v (.inr rfl)) ha.1,
      mul_nonneg ha.1 hc, mul_le_mul_of_nonneg_left sw ha.1]

theorem finite_additive {n} (h : Feasible u v a) (L : Pay n) (β : ℝ)
    (hs : PairSlack L u v β) :
    iid (alternative u v a) n L - iid (base u) n L ≤ ((1+a)^n-1)*β := by
  apply (finite_comparison u v a h n L).trans
  rw [← marked_const u v]
  apply marked_mono _ _ _ h.1
  intro t ht
  simpa [gain, honest, optimal_risk] using hs t (optimal u v t L) (pair_uses _ _ ht)
    (optimal_uses _ _ _ _)

theorem finite_multiplicative {n} (h : Feasible u v a) (L : Pay n) (α : ℝ) (hα : 0 < α)
    (hs : PairFactor L u v α) :
    iid (alternative u v a) n L - iid (base u) n L ≤
      (1-1/α)*((1+a)^n * iid (envelope u v a) n L - iid (base u) n L) := by
  apply (finite_comparison u v a h n L).trans
  have eqn := marked_honest u v a h.1 n L
  rw [honest_flat] at eqn
  rw [← eqn, add_sub_cancel_right, ← add_zero ((1-1/α)*_), ← zero_mul (marked u v a n (fun _ => 0)),
    ← marked_linear]
  apply marked_mono _ _ _ h.1
  intro t ht
  have H := hs t (optimal u v t L) (pair_uses _ _ ht) (optimal_uses _ _ _ _)
  rw [optimal_risk] at H
  change honest t L ≤ α * best u v t L at H
  simp only [gain, zero_mul, add_zero]
  field_simp
  nlinarith
end Certificate

section OfflineTests
variable (u v : Report) (a : ℝ)

def four (p₀ p₁ b₀ b₁ : ℝ) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) (k₀ : 0 ≤ b₀) (k₁ : 0 ≤ b₁)
    (total : p₀+p₁+b₀+b₁ = 1) : Atomic (Bool × Bool) where
  atom := fun (i,y) => (if i then v else u,y)
  mass := fun (i,y) => if i then (if y then b₁ else b₀) else (if y then p₁ else p₀)
  pos := by rintro ⟨i,y⟩; cases i <;> cases y <;> assumption
  total := by simp [Fintype.sum_prod_type]; linarith

theorem four_mean (p₀ p₁ b₀ b₁ : ℝ) (h₀ h₁ k₀ k₁ total) (f : Atom → ℝ) :
    (four u v p₀ p₁ b₀ b₁ h₀ h₁ k₀ k₁ total).mean f =
    p₀*f (u,false) + p₁*f (u,true) + b₀*f (v,false) + b₁*f (v,true) := by
  simp [Atomic.mean, four, Fintype.sum_prod_type]
  ring

def Ptest := four u u (1-u.val) u.val 0 0 (sub_nonneg.mpr u.2.2) u.2.1 (by rfl) (by rfl) (by ring)
def Utest (h : Feasible u v a) :=
  four u v (1-u.val-a*(1-v.val)) (u.val-a*v.val) (a*(1-v.val)) (a*v.val)
    (sub_nonneg.mpr h.2.2) (sub_nonneg.mpr h.2.1) (mul_nonneg h.1 (sub_nonneg.mpr v.2.2))
    (mul_nonneg h.1 v.2.1) (by ring)
def Ktest (h : 0 ≤ a) :=
  four u v ((1-u.val)/(1+a)) (u.val/(1+a)) (a*(1-v.val)/(1+a)) (a*v.val/(1+a))
    (div_nonneg (sub_nonneg.mpr u.2.2) (by linarith)) (div_nonneg u.2.1 (by linarith))
    (div_nonneg (mul_nonneg h (sub_nonneg.mpr v.2.2)) (by linarith))
    (div_nonneg (mul_nonneg h v.2.1) (by linarith)) (by field_simp [show 1+a ≠ 0 by linarith]; ring)

theorem Pmean : (Ptest u).mean = base u := by
  funext f
  simp [Ptest, four_mean, base, point, bern]

theorem Umean (h : Feasible u v a) : (Utest u v a h).mean = alternative u v a := by
  funext f
  rw [Utest, four_mean]
  unfold alternative point bern
  ring

theorem Kmean (h : 0 ≤ a) : (Ktest u v a h).mean = envelope u v a := by
  funext f
  rw [Ktest, four_mean]
  unfold envelope point bern
  ring

theorem point_moment (r p : Report) (z : ℚ) :
    point r p (moment z) = if r.val ≤ (z : ℝ) then p.val-r.val else 0 := by
  by_cases h : r.val ≤ (z : ℝ) <;> simp [point, bern, moment, h, bit]; ring

theorem calibrated_P : Calibrated (Ptest u).law := by
  intro z
  change ∫ x, moment z x ∂(Ptest u).measure = 0
  rw [Atomic.integral, Pmean, base, point_moment]
  simp

theorem calibrated_K (h : 0 ≤ a) : Calibrated (Ktest u v a h).law := by
  intro z
  change ∫ x, moment z x ∂(Ktest u v a h).measure = 0
  rw [Atomic.integral, Kmean, envelope, point_moment, point_moment]
  simp

theorem miscalibrated_U (h : Feasible u v a) (ha : 0 < a) (hd : u ≠ v) :
    ¬ Calibrated (Utest u v a h).law := by
  intro H
  specialize H 1
  change ∫ x, moment 1 x ∂(Utest u v a h).measure = 0 at H
  rw [Atomic.integral, Umean, alternative, point_moment, point_moment, point_moment] at H
  simp [u.2.2, v.2.2, ha.ne', sub_eq_zero] at H
  exact hd (Subtype.ext H)

end OfflineTests

def Sublinear (h : ℕ → ℝ) := Tendsto (fun n => h n / n) atTop (𝓝 0)

theorem iid_base_nonneg {n} (u : Report) (L : Loss n) : 0 ≤ iid (base u) n L.val := by
  apply iid_nonneg _ _ L.nonneg
  intro f hf
  simpa only [bern_const, base, point] using bern_mono u (f := fun _ => 0) (fun y => hf (u,y))

theorem linear_obstruction (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u v : Report)
    (hu : 0 < u.val) (hu' : u.val < 1) (hd : u ≠ v) (L : Family)
    (hc : Complete L) (hs : Sound L)
    (ht : ∀ᶠ n in atTop, PairSlack (L n).val u v (Real.exp (-h n)) ∨
      PairFactor (L n).val u v (1+Real.exp (-h n))) : Sublinear h := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (div_nonneg (hh n) n.cast_nonneg)
  intro c cpos
  let a := min (c/2) (min u.val (1-u.val))
  have ha : 0 < a := lt_min (by positivity) (lt_min hu (sub_pos.mpr hu'))
  have hac : a < c := (min_le_left _ _).trans_lt (by linarith)
  have hf : Feasible u v a := ⟨ha.le, (mul_le_of_le_one_right ha.le v.2.2).trans
    ((min_le_right _ _).trans (min_le_left _ _)), (mul_le_of_le_one_right ha.le
    (by linarith [v.2.1])).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let p := fun n => iid (base u) n (L n).val
  let k := fun n => iid (envelope u v a) n (L n).val
  let m := fun n => iid (alternative u v a) n (L n).val
  obtain ⟨ε, hε, hm⟩ := hs _ (miscalibrated_U u v a hf ha hd)
  simp_rw [Atomic.offline_eq, Umean] at hm
  have hp := hc _ (calibrated_P u)
  have hk := hc _ (calibrated_K u v a ha.le)
  simp_rw [Atomic.offline_eq, Pmean] at hp
  simp_rw [Atomic.offline_eq, Kmean] at hk
  have hp' := hp.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))
  have hk' := hk.eventually_lt_const (ENNReal.ofReal_pos.mpr zero_lt_one)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(c-a)*(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (neg_lt_zero.mpr (sub_pos.mpr hac))).mpr tendsto_natCast_atTop_atTop)
  filter_upwards [hp', hk', hm, ht, hexp.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with n hp₀ hk₀ hm₀ hbudget he hn
  have hp₁ : p n < ε/2 := lt_of_not_ge fun hx => (not_le_of_gt hp₀) (ENNReal.ofReal_le_ofReal hx)
  have hk₁ : k n < 1 := lt_of_not_ge fun hx => (not_le_of_gt hk₀) (ENNReal.ofReal_le_ofReal hx)
  have hm₁ : ε ≤ m n := (ENNReal.ofReal_le_ofReal_iff'.mp hm₀).resolve_right hε.not_ge
  have pn := iid_base_nonneg u (L n)
  have E := Real.exp_pos (-h n)
  have W : 0 ≤ (1+a)^n := by positivity
  have H : m n - p n ≤ Real.exp (-h n)*(1+a)^n := by
    rcases hbudget with hb | hb
    · have b := finite_additive u v a hf _ _ hb
      change m n - p n ≤ _ at b
      linarith
    · let e := Real.exp (-h n)
      have epos : 0 < e := E
      have b := finite_multiplicative u v a hf _ (1+e) (by linarith) hb
      change m n - p n ≤ (1-1/(1+e))*((1+a)^n*k n-p n) at b
      have coef : 0 ≤ 1-1/(1+e) := by apply sub_nonneg.mpr; apply (div_le_iff₀ (by linarith)).mpr; linarith
      have coef' : 1-1/(1+e) ≤ e := by field_simp; nlinarith [sq_nonneg e]
      have pp : 0 ≤ p n := pn
      have inner : (1+a)^n*k n-p n ≤ (1+a)^n := by nlinarith [mul_nonneg W (sub_nonneg.mpr hk₁.le)]
      exact b.trans ((mul_le_mul_of_nonneg_left inner coef).trans (mul_le_mul_of_nonneg_right coef' W))
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr
  by_contra! bad
  have bound : (1+a)^n ≤ Real.exp (a*n) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) _
  have : Real.exp (-h n)*(1+a)^n ≤ Real.exp (-(c-a)*n) := by
    apply (mul_le_mul_of_nonneg_left bound E.le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

def certain : Report := ⟨1, by norm_num, by norm_num⟩

def factor (q : Report) (x : Atom) := 1 + (x.1.val-bit x.2)/(1-min x.1.val q.val)

theorem factor_measurable (q : Report) : Measurable (factor q) := by
  have bm : Measurable bit := measurable_of_finite _
  unfold factor
  fun_prop

theorem factor_nonneg (q : Report) (hq : q.val < 1) (x : Atom) : 0 ≤ factor q x := by
  obtain ⟨r,y⟩ := x
  have d : 0 < 1-min r.val q.val := by linarith [min_le_right r.val q.val]
  cases y
  · simp [factor, bit]
    positivity [r.2.1]
  · simp [factor, bit]
    have h : -(1:ℝ) ≤ (r.val-1)/(1-min r.val q.val) :=
      (le_div_iff₀ d).mpr (by linarith [min_le_left r.val q.val])
    linarith

theorem factor_truth (q r : Report) (hq : q.val < 1) : point r r (factor q) = 1 := by
  simp [point, bern, factor, bit]
  field_simp [show 1-min r.val q.val ≠ 0 by linarith [min_le_right r.val q.val]]
  ring

theorem factor_switch (q : Report) (hq : q.val < 1) :
    factor q (q,true) = 0 ∧ factor q (certain,true) = 1 := by
  simp [factor, certain, bit]
  field_simp [(sub_pos.mpr hq).ne']
  ring

def witness (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : Loss n where
  val := fun w => b + ∏ i, factor q (w i)
  measurable := measurable_const.add (Finset.measurable_prod _ fun i _ => (factor_measurable q).comp (measurable_pi_apply i))
  nonneg := fun _ => add_nonneg hb (prod_nonneg fun _ _ => factor_nonneg _ hq _)

theorem witness_truth (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b) {n} (p : Tree n) :
    risk p p (witness q hq b hb n).val = b+1 := by
  change risk p p (fun w => b + ∏ i, factor q (w i)) = _
  rw [risk_add, risk_const, risk_prod _ _ (fun r => factor_truth q r hq)]

theorem witness_floor (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b) {n} (p s : Tree n) :
    b ≤ risk p s (witness q hq b hb n).val := by
  conv_lhs => rw [← risk_const p s b]
  exact risk_mono _ _ fun _ => le_add_of_nonneg_right (prod_nonneg fun _ _ => factor_nonneg _ hq _)

theorem witness_slack (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b) (n) :
    JointSlack (witness q hq b hb n).val 1 := by
  intro p s
  rw [witness_truth]
  linarith [witness_floor q hq b hb p s]

theorem witness_factor (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 < b) (n) :
    JointFactor (witness q hq b hb.le n).val ((b+1)/b) := by
  intro p s
  rw [witness_truth]
  conv_lhs => rw [← div_mul_cancel₀ (b+1) hb.ne']
  exact mul_le_mul_of_nonneg_left (witness_floor q hq b hb.le p s) (by positivity)

theorem certain_risk (r : Report) (n) (L : Pay n) :
    risk (productTree (flat certain n)) (productTree (flat r n)) L = L (fun _ => (r,true)) := by
  induction n with
  | zero => exact congrArg L (Subsingleton.elim _ _)
  | succ n ih =>
    change (1-1:ℝ)*_ + 1*risk (productTree (flat certain n)) (productTree (flat r n)) _ = _
    rw [sub_self, zero_mul, one_mul, zero_add, ih]
    apply congrArg L
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem witness_attained (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b)
    (n : ℕ) (hn : n ≠ 0) :
    risk (productTree (flat certain n)) (productTree (flat q n)) (witness q hq b hb n).val = b := by
  simp [certain_risk, witness, (factor_switch q hq).1, hn]

theorem iid_witness {μ : (Atom → ℝ) → ℝ} (hμ : ∀ (b c : ℝ) (f : Atom → ℝ),
    μ (fun x => b+c*f x) = b+c*μ f) (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b) (n) :
    iid μ n (witness q hq b hb n).val = b+(μ (factor q))^n := by
  suffices H : ∀ (c : ℝ), iid μ n (fun w => b+c*∏ i, factor q (w i)) = b+c*(μ (factor q))^n by
    simpa [witness] using H 1
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    intro c
    rw [iid]
    unfold after
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc, ih]
    convert hμ b (c * μ (factor q)^n) (factor q) using 1
    · congr 1; funext x; ring
    · ring

theorem endpoint_offline (q : Report) (hq : q.val < 1) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (n) :
    let L := (witness q hq b hb n).val
    iid (base q) n L = b+1 ∧ iid (alternative q certain a) n L = b+(1+a)^n ∧
      iid (envelope q certain a) n L = b+1 := by
  have h (r p : Report) (k c : ℝ) (f : Atom → ℝ) :
      point r p (fun x => k+c*f x) = k+c*point r p f := by unfold point bern; ring
  have hb' : point q certain (factor q) = 0 := by
    change (1-1:ℝ)*_ + 1*factor q (q,true) = 0
    simp [(factor_switch q hq).1]
  have bμ : ∀ k c f, base q (fun x => k+c*f x) = k+c*base q f := h q q
  have uμ : ∀ k c f, alternative q certain a (fun x => k+c*f x) =
      k+c*alternative q certain a f := by intros; simp only [alternative, h]; ring
  have kμ : ∀ k c f, envelope q certain a (fun x => k+c*f x) =
      k+c*envelope q certain a f := by
    intros
    simp only [envelope, h]
    field_simp [show 1+a ≠ 0 by linarith]
    ring
  dsimp only
  rw [iid_witness bμ, iid_witness uμ, iid_witness kμ]
  simp [base, alternative, envelope, factor_truth q q hq, factor_truth q certain hq,
    hb', show 1+a ≠ 0 by linarith]

def ProductSlack {n} (L : Pay n) (β : ℝ) := ∀ (p : Word Report n) (s : Tree n),
  honest p L - risk (productTree p) s L ≤ β

/-- Optimal universal coefficient, expressed without assuming the supremum of gains is attained. -/
theorem sharp_coefficient (q : Report) (hq₀ : 0 < q.val) (hq : q.val < 1)
    (n : ℕ) (hn : n ≠ 0) :
    IsGreatest {c : ℝ | ∀ (L : Loss n) (β : ℝ), ProductSlack L.val β →
      c*(iid (alternative q certain q.val) n L.val-iid (base q) n L.val) ≤ β}
      (((1+q.val)^n-1)⁻¹) := by
  have pos : 0 < (1+q.val)^n-1 := sub_pos.mpr (one_lt_pow₀ (by linarith) hn)
  have hf : Feasible q certain q.val := by
    simp [Feasible, certain, q.2.1, q.2.2]
  constructor
  · intro L β h
    have H := finite_additive q certain q.val hf L.val β (fun p s _ _ => h p s)
    exact (inv_mul_le_iff₀ pos).mpr H
  · intro c hc
    let L := witness q hq 0 le_rfl n
    have H := hc L 1 (fun p s => witness_slack q hq _ le_rfl n (productTree p) s)
    obtain ⟨hp,hu,_⟩ := endpoint_offline q hq q.val 0 q.2.1 le_rfl n
    change c*(iid _ n L.val-iid _ n L.val) ≤ 1 at H
    rw [show L = _ from rfl, hp, hu, zero_add, zero_add] at H
    rwa [← one_div, le_div_iff₀ pos]


section Betting

/-! For each rational threshold and stake, multiply the one-round bets along the
transcript. Their truthful means equal one, both sequentially and under a calibrated
offline law. At horizon n include the first n bets, discount the pool, cap it at one
and add a positive deterministic floor. A miscalibrated law admits a fixed bet whose
dual has mean strictly below one. Its iid product controls the shortfall after capping. -/

theorem moment_measurable (z : ℚ) : Measurable (moment z) := by
  have bm : Measurable bit := measurable_of_finite _
  unfold moment
  exact Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_fst)
    measurable_const) ((bm.comp measurable_snd).sub (measurable_subtype_coe.comp measurable_fst))
    measurable_const

theorem moment_range (z : ℚ) (x : Atom) : |moment z x| ≤ 1 := by
  obtain ⟨r,y⟩ := x
  have h₀ := r.2.1
  have h₁ := r.2.2
  unfold moment
  split
  · cases y <;> simp [bit, abs_le] <;> constructor <;> linarith
  · norm_num

abbrev Test := ℚ × ℚ
def test (i : ℕ) : Test := (Encodable.decode i).getD (0,0)
def stake (t : Test) : ℝ := max (-(1/2)) (min (1/2) (t.2 : ℝ))
def bet (t : Test) (x : Atom) := 1 + stake t * moment t.1 x
def dual (t : Test) (x : Atom) := 1 - stake t * moment t.1 x + 2*(stake t)^2

theorem stake_range (t : Test) : |stake t| ≤ 1/2 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem bet_bounds (t : Test) (x : Atom) : 0 ≤ bet t x ∧ 0 ≤ dual t x ∧
    1 ≤ bet t x * dual t x := by
  have ax : |stake t * moment t.1 x| ≤ |stake t| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (moment_range _ _)
  have bd := abs_le.mp (ax.trans (stake_range t))
  have sq := sq_le_sq' (abs_le.mp ax).1 (abs_le.mp ax).2
  rw [sq_abs] at sq
  unfold bet dual
  refine ⟨by linarith, by nlinarith [sq_nonneg (stake t)], ?_⟩
  nlinarith only [sq, mul_nonneg (by linarith : 0 ≤ 1+2*(stake t*moment t.1 x)) (sq_nonneg (stake t))]

theorem bet_honest (t : Test) (r : Report) : point r r (bet t) = 1 := by
  have H := point_moment r r t.1
  simp only [sub_self, ite_self] at H
  unfold point bern at H ⊢
  unfold bet
  linear_combination stake t * H

def savings {n} (t : Test) (w : Word Atom n) := ∏ i, bet t (w i)
def pool {n} (w : Word Atom n) := ∑ j ∈ range n, savings (test j) w
def floorCost (n : ℕ) : ℝ := 1/(n+1)
def scale (h : ℕ → ℝ) (n : ℕ) := Real.exp (-h n) * (floorCost n)^2

theorem floor_range (n : ℕ) : 0 < floorCost n ∧ floorCost n ≤ 1 := by
  unfold floorCost
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem scale_pos (h n) : 0 < scale h n := by
  unfold scale
  positivity [(floor_range n).1]

theorem pool_nonneg {n} (w : Word Atom n) : 0 ≤ pool w :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (bet_bounds _ _).1

theorem pool_measurable (n) : Measurable (@pool n) := by
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_prod
  intro i _
  exact (measurable_const.add (measurable_const.mul (moment_measurable _))).comp
    (measurable_pi_apply i)

def score (h : ℕ → ℝ) : Family := fun n =>
  ⟨fun w => (1/2:ℝ)*(floorCost n + min 1 (scale h n * pool w)),
    measurable_const.mul (measurable_const.add (measurable_const.min
      (measurable_const.mul (pool_measurable n)))),
    fun w => mul_nonneg (by norm_num) (add_nonneg (floor_range n).1.le
      (le_min zero_le_one (mul_nonneg (scale_pos h n).le (pool_nonneg w))))⟩

theorem score_bounded (h) : Bounded (score h) := by
  intro n w
  change 1/2*(_+_) ≤ (1:ℝ)
  linarith [(floor_range n).2, min_le_left 1 (scale h n * pool w)]

theorem score_floor (h n) (w : Word Atom n) : 1/2*floorCost n ≤ (score h n).val w := by
  change _ ≤ 1/2*(_+_)
  linarith [le_min zero_le_one (mul_nonneg (scale_pos h n).le (pool_nonneg w))]

theorem score_upper (h n) (w : Word Atom n) :
    (score h n).val w ≤ 1/2*(floorCost n + scale h n * pool w) := by
  change 1/2*(_+_) ≤ _
  linarith [min_le_right 1 (scale h n * pool w)]

theorem risk_sum {n} (p s : Tree n) (k : ℕ) (F : ℕ → Pay n) :
    risk p s (fun w => ∑ j ∈ range k, F j w) = ∑ j ∈ range k, risk p s (F j) := by
  induction k with
  | zero => simp
  | succ k ih => simp [sum_range_succ, risk_add, ih]

theorem pool_honest {n} (p : Tree n) : risk p p pool = n := by
  change risk p p (fun w => ∑ j ∈ range n, savings (test j) w) = _
  rw [risk_sum]
  have H (j : ℕ) : risk p p (savings (test j)) = 1 := risk_prod _ _ (bet_honest _)
  simp [H]

theorem scale_budget (h n) : scale h n*n ≤ Real.exp (-h n)*floorCost n := by
  have hn : floorCost n*n ≤ 1 := by
    unfold floorCost
    field_simp
    linarith
  unfold scale
  nlinarith only [mul_nonneg (mul_nonneg (Real.exp_pos (-h n)).le (floor_range n).1.le)
    (sub_nonneg.mpr hn)]

theorem score_joint (h n) : JointFactor (score h n).val (1+Real.exp (-h n)) := by
  intro p s
  have H := risk_mono p p (score_upper h n)
  rw [risk_smul, risk_add, risk_const, risk_smul, pool_honest] at H
  have F := risk_mono p s (score_floor h n)
  rw [risk_const] at F
  have e := Real.exp_pos (-h n)
  nlinarith only [H, F, scale_budget h n, mul_nonneg e.le (sub_nonneg.mpr F)]

theorem moment_integrable (P : Law) (z) : Integrable (moment z) (P : Measure Atom) :=
  Integrable.of_bound (moment_measurable z).aestronglyMeasurable 1 (ae_of_all _ (moment_range z))

theorem bet_integrable (P : Law) (t : Test) : Integrable (bet t) (P : Measure Atom) :=
  (integrable_const 1).add ((moment_integrable P t.1).const_mul _)

theorem dual_integrable (P : Law) (t : Test) : Integrable (dual t) (P : Measure Atom) :=
  ((integrable_const 1).sub ((moment_integrable P t.1).const_mul _)).add (integrable_const _)

abbrev sample (P : Law) (n : ℕ) := Measure.pi (fun _ : Fin n => (P : Measure Atom))

theorem pool_integrable (P : Law) (n) : Integrable (@pool n) (sample P n) :=
  integrable_finsetSum _ fun j _ => Integrable.fintype_prod (fun _ => bet_integrable P (test j))

theorem score_integrable (P : Law) (h n) : Integrable (score h n).val (sample P n) :=
  Integrable.of_bound (score h n).measurable.aestronglyMeasurable 1 (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg ((score h n).nonneg w)]
    exact score_bounded h n w)

theorem offline_score (P : Law) (h n) : offline P (score h n) =
    ENNReal.ofReal (∫ w, (score h n).val w ∂sample P n) :=
  (ofReal_integral_eq_lintegral_ofReal (score_integrable _ _ _) (ae_of_all _ (score h n).nonneg)).symm

theorem pool_calibrated (P : Law) (hc : Calibrated P) (n) :
    ∫ w, pool w ∂sample P n = n := by
  have one (t : Test) : ∫ x, bet t x ∂(P : Measure Atom) = 1 := by
    unfold bet
    rw [integral_add (integrable_const _) ((moment_integrable P _).const_mul _), integral_const_mul, hc]
    simp
  unfold pool savings
  rw [integral_finsetSum _ (fun j _ => Integrable.fintype_prod (fun _ => bet_integrable P (test j)))]
  simp [integral_fintype_prod_eq_pow, one]

theorem score_complete (h) (hh : ∀ n, 0 ≤ h n) : Complete (score h) := by
  intro P hc
  simp_rw [offline_score]
  apply (show ENNReal.ofReal (0:ℝ) = 0 by simp) ▸ ENNReal.tendsto_ofReal ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact fun n => integral_nonneg (score h n).nonneg
  intro n
  have H := integral_mono (score_integrable P h n)
    (((integrable_const _).add ((pool_integrable P n).const_mul (scale h n))).const_mul (1/2:ℝ))
    (score_upper h n)
  change (∫ w, (score h n).val w ∂sample P n) ≤ ∫ w, 1/2*(floorCost n+scale h n*pool w) ∂sample P n at H
  rw [integral_const_mul, integral_add (integrable_const _) ((pool_integrable P n).const_mul _),
    integral_const_mul, pool_calibrated P hc] at H
  simp only [integral_const, probReal_univ, one_smul] at H
  change _ ≤ floorCost n
  have e : Real.exp (-h n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hh n])
  linarith [scale_budget h n, mul_le_of_le_one_left (floor_range n).1.le e]

theorem detects (P : Law) (hu : ¬ Calibrated P) :
    ∃ t : Test, (∫ x, dual t x ∂(P : Measure Atom)) < 1 := by
  unfold Calibrated at hu
  push Not at hu
  obtain ⟨z,hz⟩ := hu
  let m := ∫ x, moment z x ∂(P : Measure Atom)
  have hm : 0 < |m| := abs_pos.mpr hz
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1/2) (half_pos hm))
  have hs₁ := hs'.trans_le (min_le_left _ _)
  have hs₂ := hs'.trans_le (min_le_right _ _)
  have calcMean (t : Test) : (∫ x, dual t x ∂(P : Measure Atom)) =
      1-stake t*(∫ x, moment t.1 x ∂(P : Measure Atom)) + 2*(stake t)^2 := by
    unfold dual
    have hi : Integrable (fun x => 1-stake t*moment t.1 x) (P : Measure Atom) :=
      (integrable_const _).sub ((moment_integrable P _).const_mul _)
    rw [integral_add hi (integrable_const _),
      integral_sub (integrable_const _) ((moment_integrable P _).const_mul _), integral_const_mul]
    simp
  rcases lt_or_gt_of_ne hz with hm' | hm'
  · refine ⟨(z,-s), ?_⟩
    rw [calcMean]
    have st : stake (z,-s) = -(s:ℝ) := by
      simp only [stake, Rat.cast_neg, min_eq_right (by linarith : -(s:ℝ) ≤ 1/2),
        max_eq_right (by linarith : -(1/2:ℝ) ≤ -(s:ℝ))]
    rw [st]
    change 1- - (s:ℝ)*m + 2*(-(s:ℝ))^2 < 1
    rw [abs_of_neg hm'] at hs₂
    nlinarith [mul_pos hs (show 0 < -m-2*s by linarith)]
  · refine ⟨(z,s), ?_⟩
    rw [calcMean]
    have st : stake (z,s) = (s:ℝ) := by
      simp only [stake, min_eq_right hs₁.le, max_eq_right (by linarith : -(1/2:ℝ) ≤ (s:ℝ))]
    rw [st]
    change 1-(s:ℝ)*m+2*(s:ℝ)^2 < 1
    rw [abs_of_pos hm'] at hs₂
    nlinarith [mul_pos hs (show 0 < m-2*s by linarith)]


theorem dual_lower (h n) (t : Test) (ht : Encodable.encode t < n) (w : Word Atom n) :
    (1-(scale h n)⁻¹*(∏ i, dual t (w i)))/2 ≤ (score h n).val w := by
  let D := ∏ i, dual t (w i)
  have hd : 0 ≤ D := prod_nonneg fun _ _ => (bet_bounds _ _).2.1
  have hprod : 1 ≤ savings t w * D := by
    unfold savings
    dsimp only [D]
    rw [← prod_mul_distrib]
    exact one_le_prod fun _ _ => (bet_bounds _ _).2.2
  have hscale := scale_pos h n
  have floor₀ := (floor_range n).1
  change (1-(scale h n)⁻¹*D)/2 ≤ 1/2*(floorCost n+min 1 (scale h n*pool w))
  by_cases small : scale h n*pool w < 1
  · have selected : savings t w ≤ pool w := by
      have b := single_le_sum (f := fun j => savings (test j) w)
        (fun _ _ => prod_nonneg fun _ _ => (bet_bounds _ _).1) (mem_range.mpr ht)
      have ht' : test (Encodable.encode t) = t := by unfold test; rw [Encodable.encodek]; rfl
      rw [ht'] at b
      exact b
    have hm : scale h n*savings t w ≤ 1 :=
      (mul_le_mul_of_nonneg_left selected hscale.le).trans small.le
    have hD : scale h n ≤ D := calc
      _ = scale h n*1 := (mul_one _).symm
      _ ≤ scale h n*(savings t w*D) := mul_le_mul_of_nonneg_left hprod hscale.le
      _ = (scale h n*savings t w)*D := (mul_assoc ..).symm
      _ ≤ D := mul_le_of_le_one_left hd hm
    have hinv : 1 ≤ (scale h n)⁻¹*D := (le_inv_mul_iff₀ hscale).mpr (by simpa using hD)
    rw [min_eq_right small.le]
    linarith [mul_nonneg hscale.le (pool_nonneg w)]
  · rw [min_eq_left (le_of_not_gt small)]
    linarith [mul_nonneg (inv_nonneg.mpr hscale.le) hd]

/-- The sublinear exponent and the quadratic normalization are dominated by
the exponential decay of a fixed dual product. -/
theorem scaled_decay (h : ℕ → ℝ) (hh : Sublinear h) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ n in atTop, (scale h n)⁻¹ * r^n ≤ 1/2 := by
  let R := (1+r)/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hR' : R < 1 := by dsimp [R]; linarith
  let c := -(Real.log R)/2
  have hc : 0 < c := by dsimp [c]; linarith [Real.log_neg hR hR']
  let ρ := Real.exp c * R
  have hρ : 0 ≤ ρ := mul_nonneg (Real.exp_pos _).le hR.le
  have hρ' : ρ < 1 := by
    change Real.exp c * R < 1
    nth_rw 1 [← Real.exp_log hR]
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    dsimp [c]; linarith [Real.log_neg hR hR']
  have decay := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ hρ').eventually_lt_const
    (by norm_num : (0:ℝ)<1/8)
  filter_upwards [hh.eventually_lt_const hc, decay, eventually_ge_atTop 1] with n hn he hn₁
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have nh : h n ≤ (n:ℝ)*c := by
    have H := (div_lt_iff₀ (by linarith : (0:ℝ)<n)).mp hn
    linarith
  have hp : Real.exp (h n)*r^n ≤ ρ^n := by
    rw [show ρ^n = Real.exp ((n:ℝ)*c)*R^n by simp [ρ, mul_pow, Real.exp_nat_mul]]
    exact mul_le_mul (Real.exp_le_exp.mpr nh)
      (pow_le_pow_left₀ hr (by dsimp [R]; linarith) _) (pow_nonneg hr _) (Real.exp_pos _).le
  have eqn : (scale h n)⁻¹ * r^n = ((n:ℝ)+1)^2*(Real.exp (h n)*r^n) := by
    simp [scale, floorCost, Real.exp_neg]
    ring
  rw [eqn]
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
  have poly : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by linarith : 0 ≤ 3*(n:ℝ)+1)]
  change (n:ℝ)^2*ρ^n < 1/8 at he
  linarith [mul_le_mul_of_nonneg_right poly (pow_nonneg hρ n)]

theorem score_sound (h) (hh : Sublinear h) : Sound (score h) := by
  intro P hu
  obtain ⟨t,ht⟩ := detects P hu
  let r := ∫ x, dual t x ∂(P : Measure Atom)
  have hr : 0 ≤ r := integral_nonneg fun x => (bet_bounds _ x).2.1
  refine ⟨1/4, by norm_num, ?_⟩
  filter_upwards [scaled_decay h hh r hr ht, eventually_gt_atTop (Encodable.encode t)] with n hn hi
  rw [offline_score]
  apply ENNReal.ofReal_le_ofReal
  have hiD : Integrable (fun w : Word Atom n => ∏ i, dual t (w i)) (sample P n) :=
    Integrable.fintype_prod fun _ => dual_integrable P t
  have hiL : Integrable (fun w : Word Atom n => (1-(scale h n)⁻¹*(∏ i, dual t (w i)))/2) (sample P n) :=
    ((integrable_const _).sub (hiD.const_mul _)).div_const _
  have H := integral_mono hiL (score_integrable P h n) (dual_lower h n t hi)
  rw [integral_div, integral_sub (integrable_const _) (hiD.const_mul _), integral_const_mul,
    integral_fintype_prod_eq_pow, Fintype.card_fin] at H
  simp only [integral_const, probReal_univ, one_smul] at H
  change (1-(scale h n)⁻¹*r^n)/2 ≤ _ at H
  linarith
end Betting

def JointAchievable (h : ℕ → ℝ) := ∃ L : Family, Bounded L ∧ Complete L ∧ Sound L ∧
  ∀ n, JointFactor (L n).val (1+Real.exp (-h n))
def PairAchievable (h : ℕ → ℝ) (u v : Report) := ∃ L : Family, Complete L ∧ Sound L ∧
  ∀ᶠ n in atTop, PairFactor (L n).val u v (1+Real.exp (-h n))
def JointAdditive (h : ℕ → ℝ) := ∃ L : Family, Bounded L ∧ Complete L ∧ Sound L ∧
  ∀ n, JointSlack (L n).val (Real.exp (-h n))
def PairAdditive (h : ℕ → ℝ) (u v : Report) := ∃ L : Family, Complete L ∧ Sound L ∧
  ∀ᶠ n in atTop, PairSlack (L n).val u v (Real.exp (-h n))

theorem exponent_characterization (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u v : Report)
    (hu : 0 < u.val) (hu' : u.val < 1) (hd : u ≠ v) :
    (Sublinear h ↔ JointAchievable h) ∧ (Sublinear h ↔ PairAchievable h u v) := by
  have a (s : Sublinear h) : JointAchievable h :=
    ⟨score h, score_bounded h, score_complete h hh, score_sound h s, score_joint h⟩
  have b : JointAchievable h → PairAchievable h u v := by
    rintro ⟨L,_,hc,hs,H⟩
    exact ⟨L,hc,hs,Eventually.of_forall fun n p t _ _ => H n (productTree p) t⟩
  have c : PairAchievable h u v → Sublinear h := by
    rintro ⟨L,hc,hs,H⟩
    exact linear_obstruction h hh u v hu hu' hd L hc hs (H.mono fun _ ht => Or.inr ht)
  exact ⟨⟨a, c ∘ b⟩, ⟨b ∘ a, c⟩⟩

theorem additive_characterization (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u v : Report)
    (hu : 0 < u.val) (hu' : u.val < 1) (hd : u ≠ v) :
    (Sublinear h ↔ JointAdditive h) ∧ (Sublinear h ↔ PairAdditive h u v) := by
  have a (s : Sublinear h) : JointAdditive h := by
    refine ⟨score h, score_bounded h, score_complete h hh, score_sound h s, ?_⟩
    intro n p t
    have B := risk_mono p t (score_bounded h n)
    rw [risk_const] at B
    nlinarith only [score_joint h n p t, mul_le_of_le_one_right (Real.exp_pos (-h n)).le B]
  have b : JointAdditive h → PairAdditive h u v := by
    rintro ⟨L,_,hc,hs,H⟩
    exact ⟨L,hc,hs,Eventually.of_forall fun n p t _ _ => H n (productTree p) t⟩
  have c : PairAdditive h u v → Sublinear h := by
    rintro ⟨L,hc,hs,H⟩
    exact linear_obstruction h hh u v hu hu' hd L hc hs (H.mono fun _ ht => Or.inl ht)
  exact ⟨⟨a, c ∘ b⟩, ⟨b ∘ a, c⟩⟩

/-! The rational tests express exactly the conditional-expectation definition. -/
def reportValue (x : Atom) := x.1.val
def outcomeValue (x : Atom) := bit x.2
abbrev reportInfo : MeasurableSpace Atom := MeasurableSpace.comap reportValue inferInstance

theorem report_measurable : Measurable reportValue := measurable_subtype_coe.comp measurable_fst
theorem outcome_measurable : Measurable outcomeValue := (measurable_of_finite bit).comp measurable_snd

theorem report_integrable (P : Law) : Integrable reportValue (P : Measure Atom) :=
  Integrable.of_bound report_measurable.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    change ‖x.1.val‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg x.1.2.1]; exact x.1.2.2)

theorem outcome_integrable (P : Law) : Integrable outcomeValue (P : Measure Atom) :=
  Integrable.of_bound outcome_measurable.aestronglyMeasurable 1 (ae_of_all _ fun ⟨_,y⟩ => by
    cases y <;> norm_num [outcomeValue, bit])

def discrepancy (P : Law) : SignedMeasure ℝ :=
  ((P : Measure Atom).withDensityᵥ (fun x => outcomeValue x - reportValue x)).map reportValue

theorem discrepancy_apply (P : Law) {s : Set ℝ} (hs : MeasurableSet s) :
    discrepancy P s = ∫ x in reportValue ⁻¹' s, outcomeValue x-reportValue x ∂(P : Measure Atom) := by
  rw [discrepancy, VectorMeasure.map_apply _ report_measurable hs]
  exact withDensityᵥ_apply ((outcome_integrable P).sub (report_integrable P)) (report_measurable hs)

theorem discrepancy_cut (P : Law) (z : ℚ) :
    discrepancy P (Set.Iic (z:ℝ)) = ∫ x, moment z x ∂(P : Measure Atom) := by
  rw [discrepancy_apply P measurableSet_Iic, ← integral_indicator (report_measurable measurableSet_Iic)]
  rfl

theorem discrepancy_zero (P : Law) (hc : Calibrated P) : discrepancy P = 0 := by
  refine VectorMeasure.ext_of_generateFrom _ ?_ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_
  · intro s hs
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hs
    obtain rfl := Set.mem_singleton_iff.mp hz
    simpa [discrepancy_cut] using hc z
  · have H := discrepancy_cut P 1
    rw [hc, discrepancy_apply P measurableSet_Iic] at H
    have allcut : reportValue ⁻¹' Set.Iic ((1:ℚ):ℝ) = Set.univ :=
      Set.eq_univ_of_forall fun x => by simpa [reportValue] using x.1.2.2
    rw [allcut] at H
    simpa [discrepancy_apply P MeasurableSet.univ] using H

theorem calibrated_iff_conditional (P : Law) :
    Calibrated P ↔ reportValue =ᵐ[(P : Measure Atom)] (P : Measure Atom)[outcomeValue | reportInfo] := by
  have hm : reportInfo ≤ (inferInstance : MeasurableSpace Atom) := report_measurable.comap_le
  constructor
  · intro hc
    apply ae_eq_condExp_of_forall_setIntegral_eq hm (outcome_integrable P)
      (fun _ _ _ => (report_integrable P).integrableOn)
    · rintro s ⟨b,hb,rfl⟩ _
      have H := discrepancy_apply P hb
      rw [discrepancy_zero P hc, zero_apply,
        integral_sub (outcome_integrable P).integrableOn (report_integrable P).integrableOn] at H
      linarith
    · exact (show Measurable[reportInfo] reportValue from Measurable.of_comap_le le_rfl).aestronglyMeasurable
  · intro H z
    rw [← discrepancy_cut, discrepancy_apply P measurableSet_Iic,
      integral_sub (outcome_integrable P).integrableOn (report_integrable P).integrableOn]
    apply sub_eq_zero.mpr
    have hs : MeasurableSet[reportInfo] (reportValue ⁻¹' Set.Iic (z:ℝ)) :=
      ⟨_,measurableSet_Iic,rfl⟩
    exact (setIntegral_condExp hm (outcome_integrable P) hs).symm.trans
      (integral_congr_ae (ae_restrict_of_ae H.symm))

/-! Direct finite joint probability tables and the chain rule, including null histories. -/
abbrev Outcomes (n : ℕ) := Word Bool n
def branch {n} (W : Outcomes (n+1) → ℝ) (y : Bool) (w : Outcomes n) := W (Fin.cons y w)
def mass {n} (W : Outcomes n → ℝ) := ∑ w, W w

theorem mass_split {n} (W : Outcomes (n+1) → ℝ) :
    mass W = mass (branch W false) + mass (branch W true) := by
  rw [mass, ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  simp [Fintype.sum_prod_type, Fin.consEquiv, mass, branch, add_comm]

structure JointLaw (n : ℕ) where
  weight : Outcomes n → ℝ
  pos : ∀ y, 0 ≤ weight y
  total : mass weight = 1

def transcript : {n : ℕ} → Tree n → Outcomes n → Word Atom n
  | 0, _, _ => Fin.elim0
  | _+1, s, w => Fin.cons (s.1,w 0) (transcript (s.2 (w 0)) (Fin.tail w))

def expected {n} (π : JointLaw n) (s : Tree n) (L : Pay n) :=
  ∑ w, π.weight w * L (transcript s w)

/-- At each prefix of positive mass, the truthful report is the conditional
probability of a one. Multiplication by the prefix mass also covers null histories. -/
def IsTruth : {n : ℕ} → (Outcomes n → ℝ) → Tree n → Prop
  | 0, _, _ => True
  | _+1, W, p => mass W*p.1.val = mass (branch W true) ∧ ∀ y, IsTruth (branch W y) (p.2 y)

theorem exists_truth {n} (W : Outcomes n → ℝ) (hw : ∀ w, 0 ≤ W w) : ∃ p, IsTruth W p := by
  induction n with
  | zero => exact ⟨(),trivial⟩
  | succ n ih =>
    let b := mass (branch W true)
    let d := mass W
    have hb : 0 ≤ b := sum_nonneg fun _ _ => hw _
    have hf : 0 ≤ mass (branch W false) := sum_nonneg fun _ _ => hw _
    have hbd : b ≤ d := by change _ ≤ mass W; rw [mass_split]; linarith only [hf]
    have hd := hb.trans hbd
    let r : Report := ⟨b/d, div_nonneg hb hd, by
      rcases eq_or_lt_of_le hd with h|h
      · simp [← h]
      · exact (div_le_one h).mpr hbd⟩
    choose sub hsub using fun y => ih (branch W y) (fun w => hw _)
    refine ⟨(r,sub), ?_, hsub⟩
    change d*(b/d) = b
    by_cases h : d = 0
    · rw [h] at hbd ⊢; linarith
    · field_simp

theorem weighted_risk {n} (W : Outcomes n → ℝ) (p s : Tree n) (hp : IsTruth W p) (L : Pay n) :
    mass W*risk p s L = ∑ w, W w*L (transcript s w) := by
  induction n with
  | zero => simp [mass, risk, transcript]
  | succ n ih =>
    have h₁ := hp.1
    have h₀ : mass W*(1-p.1.val) = mass (branch W false) := by
      linarith only [h₁, mass_split W]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk, transcript, Fin.cons_zero, Fin.tail_cons,
      risk, bern, mul_add, ← mul_assoc, h₀, h₁, ih _ _ _ (hp.2 false), ih _ _ _ (hp.2 true)]
    unfold branch after
    ring

theorem expected_eq_risk {n} (π : JointLaw n) (p s : Tree n) (hp : IsTruth π.weight p)
    (L : Pay n) : expected π s L = risk p s L := by
  simpa [π.total, expected] using (weighted_risk π.weight p s hp L).symm

theorem positive_joint_tables (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hs : Sublinear h) :
    Bounded (score h) ∧ Complete (score h) ∧ Sound (score h) ∧
      ∀ n (π : JointLaw n) (p s : Tree n), IsTruth π.weight p →
        expected π p (score h n).val ≤ (1+Real.exp (-h n))*expected π s (score h n).val := by
  refine ⟨score_bounded h, score_complete h hh, score_sound h hs, ?_⟩
  intro n π p s hp
  simpa only [expected_eq_risk π p _ hp] using score_joint h n p s

def bernMass (p : Report) (y : Bool) : ℝ := if y then p.val else 1-p.val
def independent {n} (p : Word Report n) : JointLaw n where
  weight := fun w => ∏ i, bernMass (p i) (w i)
  pos := fun _ => prod_nonneg fun i _ => by
    unfold bernMass
    split
    · exact (p i).2.1
    · exact sub_nonneg.mpr (p i).2.2
  total := by
    unfold mass
    rw [← Fintype.prod_sum]
    simp [bernMass]

theorem truth_smul {n} (c : ℝ) (W : Outcomes n → ℝ) (p : Tree n) (hp : IsTruth W p) :
    IsTruth (fun w => c*W w) p := by
  induction n with
  | zero => trivial
  | succ n ih =>
    constructor
    · change (∑ w, c * W w) * _ = ∑ w, c * W (Fin.cons true w)
      rw [← mul_sum, ← mul_sum, mul_assoc]
      exact congrArg (c*·) hp.1
    · exact fun y => ih (branch W y) _ (hp.2 y)

theorem independent_truth {n} (p : Word Report n) : IsTruth (independent p).weight (productTree p) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hb (y : Bool) : branch (independent p).weight y =
        fun w => bernMass (p 0) y*(independent (Fin.tail p)).weight w := by
      funext w
      simp [branch, independent, Fin.prod_univ_succ, Fin.tail]
    constructor
    · rw [(independent p).total, hb]
      rw [mass, ← mul_sum]
      change 1*(p 0).val = (p 0).val*mass (independent (Fin.tail p)).weight
      rw [(independent _).total, mul_one, one_mul]
    · intro y
      rw [hb]
      exact truth_smul _ _ _ (ih (Fin.tail p))

def TableFactor {n} (L : Pay n) (α : ℝ) := ∀ (π : JointLaw n) (p s : Tree n),
  IsTruth π.weight p → expected π p L ≤ α*expected π s L

def TablePairFactor {n} (L : Pay n) (u v : Report) (α : ℝ) :=
  ∀ (p : Word Report n) (s : Tree n), Uses u v (productTree p) → Uses u v s →
    expected (independent p) (productTree p) L ≤ α*expected (independent p) s L

theorem table_pair_iff {n} (L : Pay n) (u v : Report) (α : ℝ) :
    TablePairFactor L u v α ↔ PairFactor L u v α := by
  unfold TablePairFactor PairFactor
  simp only [expected_eq_risk _ _ _ (independent_truth _)]

theorem raw_exponent_characterization (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u v : Report)
    (hu : 0 < u.val) (hu' : u.val < 1) (hd : u ≠ v) :
    (Sublinear h ↔ ∃ L : Family, Bounded L ∧ Complete L ∧ Sound L ∧
      ∀ n, TableFactor (L n).val (1+Real.exp (-h n))) ∧
    (Sublinear h ↔ ∃ L : Family, Complete L ∧ Sound L ∧
      ∀ᶠ n in atTop, TablePairFactor (L n).val u v (1+Real.exp (-h n))) := by
  have H := exponent_characterization h hh u v hu hu' hd
  constructor
  · constructor
    · exact fun s => ⟨score h, positive_joint_tables h hh s⟩
    · rintro ⟨L,_,hc,hs,ht⟩
      refine H.2.mpr ⟨L,hc,hs,Eventually.of_forall fun n => (table_pair_iff ..).mp ?_⟩
      exact fun p s _ _ => ht n _ _ s (independent_truth p)
  · simpa only [table_pair_iff, PairAchievable] using H.2

theorem Atomic.real_offline {ι} [Fintype ι] (A : Atomic ι) {n} (L : Loss n) :
    (offline A.law L).toReal = iid A.mean n L.val := by
  rw [A.offline_eq, ENNReal.toReal_ofReal]
  exact iid_nonneg (fun _ h => sum_nonneg fun i _ => mul_nonneg (A.pos i) (h _)) _ L.nonneg

def gap {n} (u v : Report) (a : ℝ) (hf : Feasible u v a) (L : Loss n) :=
  (offline (Utest u v a hf).law L).toReal - (offline (Ptest u).law L).toReal

theorem gap_eq {n} (u v : Report) (a : ℝ) (hf : Feasible u v a) (L : Loss n) :
    gap u v a hf L = iid (alternative u v a) n L.val-iid (base u) n L.val := by
  simp [gap, Atomic.real_offline, Umean, Pmean]

theorem finite_factor_bound {n} (u v : Report) (a : ℝ) (hf : Feasible u v a) (L : Loss n)
    (α : ℝ) (hα : 0 < α) (hs : TablePairFactor L.val u v α) :
    gap u v a hf L ≤ (1-1/α)*((1+a)^n*(offline (Ktest u v a hf.1).law L).toReal -
      (offline (Ptest u).law L).toReal) := by
  simpa [gap_eq, Atomic.real_offline, Kmean, Pmean] using finite_multiplicative u v a hf L.val α hα
    ((table_pair_iff ..).mp hs)

def pairAdv {n} (L : Pay n) (u v : Report) : ℝ≥0∞ :=
  ⨆ (p : Word Report n) (s : Tree n) (_ : Uses u v (productTree p)) (_ : Uses u v s),
    ENNReal.ofReal (honest p L-risk (productTree p) s L)

def productAdv {n} (L : Pay n) : ℝ≥0∞ :=
  ⨆ (p : Word Report n) (s : Tree n), ENNReal.ofReal (honest p L-risk (productTree p) s L)

theorem pairAdv_le_productAdv {n} (L : Pay n) (u v : Report) : pairAdv L u v ≤ productAdv L :=
  iSup_le fun p => iSup_le fun s => iSup_le fun _ => iSup_le fun _ =>
    le_iSup_of_le p (le_iSup_of_le s le_rfl)

theorem pair_slack_iff {n} (L : Pay n) (u v : Report) (β : ℝ) (hb : 0 ≤ β) :
    PairSlack L u v β ↔ pairAdv L u v ≤ ENNReal.ofReal β := by
  simp only [PairSlack, pairAdv, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hb, honest]

theorem finite_advantage_bound {n} (u v : Report) (a : ℝ) (ha : 0 < a) (hf : Feasible u v a)
    (hn : n ≠ 0) (L : Loss n) :
    ENNReal.ofReal (gap u v a hf L) ≤ ENNReal.ofReal ((1+a)^n-1)*pairAdv L.val u v := by
  have hH : 0 < (1+a)^n-1 := sub_pos.mpr (one_lt_pow₀ (by linarith) hn)
  by_cases top : pairAdv L.val u v = ⊤
  · simp [top, (ENNReal.ofReal_pos.mpr hH).ne']
  · let β := (pairAdv L.val u v).toReal
    have hβ : ENNReal.ofReal β = pairAdv L.val u v := ENNReal.ofReal_toReal top
    rw [← hβ, ← ENNReal.ofReal_mul hH.le, gap_eq]
    apply ENNReal.ofReal_le_ofReal
    exact finite_additive u v a hf _ β ((pair_slack_iff _ _ _ _ ENNReal.toReal_nonneg).mpr hβ.ge)

theorem witness_advantage (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 ≤ b) (n) (hn : n ≠ 0) :
    pairAdv (witness q hq b hb n).val q certain = 1 ∧ productAdv (witness q hq b hb n).val = 1 := by
  let L := (witness q hq b hb n).val
  have lower : 1 ≤ pairAdv L q certain := by
    let p := flat certain n
    let s := productTree (flat q n)
    have ht : Uses q certain (productTree p) := pair_uses _ _ (fun _ => Or.inr rfl)
    have hs : Uses q certain s := pair_uses _ _ (fun _ => Or.inl rfl)
    have row : ENNReal.ofReal (honest p L-risk (productTree p) s L) = 1 := by
      simp [p, s, L, honest, witness_truth, witness_attained, hn]
    rw [← row]
    exact le_iSup_of_le p (le_iSup_of_le s (le_iSup_of_le ht (le_iSup_of_le hs le_rfl)))
  have upper : productAdv L ≤ 1 := by
    refine iSup_le fun p => iSup_le fun s => ?_
    exact (ENNReal.ofReal_le_ofReal (witness_slack q hq b hb n (productTree p) s)).trans_eq
      ENNReal.ofReal_one
  have mid := pairAdv_le_productAdv L q certain
  exact ⟨(mid.trans upper).antisymm lower, upper.antisymm (lower.trans mid)⟩

theorem endpoint_feasible (q : Report) (a : ℝ) (ha : 0 ≤ a) (haq : a ≤ q.val) :
    Feasible q certain a := by simpa [Feasible, certain, q.2.2] using And.intro ha haq

theorem exact_endpoint (q : Report) (hq : q.val < 1) (a α : ℝ) (ha : 0 < a) (haq : a ≤ q.val)
    (hα : 1 < α) (n : ℕ) (hn : n ≠ 0) :
    let hf := endpoint_feasible q a ha.le haq
    ∃ L : Loss n, JointFactor L.val α ∧ productAdv L.val = 1 ∧
      gap q certain a hf L = (1+a)^n-1 ∧
      gap q certain a hf L = (1-1/α)*((1+a)^n*(offline (Ktest q certain a ha.le).law L).toReal -
        (offline (Ptest q).law L).toReal) := by
  let b := 1/(α-1)
  have hb : 0 < b := one_div_pos.mpr (sub_pos.mpr hα)
  let L := witness q hq b hb.le n
  have hfac : (b+1)/b = α := by dsimp [b]; field_simp [sub_ne_zero.mpr hα.ne']; ring
  refine ⟨L, hfac ▸ witness_factor q hq b hb n, (witness_advantage q hq b hb.le n hn).2, ?_, ?_⟩
  all_goals obtain ⟨hp,hu,hk⟩ := endpoint_offline q hq a b ha.le hb.le n
  · rw [gap_eq, hu, hp]; ring
  · simp only [gap_eq, Atomic.real_offline, Kmean, Pmean, L, hu, hp, hk]
    dsimp only [b]
    field_simp [sub_ne_zero.mpr hα.ne', show α ≠ 0 by linarith]
    ring

theorem sharp_universal (q : Report) (hq₀ : 0 < q.val) (hq : q.val < 1) (n : ℕ) (hn : n ≠ 0) :
    let hf := endpoint_feasible q q.val hq₀.le le_rfl
    IsGreatest {c : ℝ | ∀ L : Loss n, ENNReal.ofReal (c*gap q certain q.val hf L) ≤ productAdv L.val}
      (((1+q.val)^n-1)⁻¹) := by
  dsimp only
  have hf := endpoint_feasible q q.val hq₀.le le_rfl
  have pos : 0 < (1+q.val)^n-1 := sub_pos.mpr (one_lt_pow₀ (by linarith) hn)
  constructor
  · intro L
    by_cases top : productAdv L.val = ⊤
    · simp [top]
    · let β := (productAdv L.val).toReal
      have hβ : ENNReal.ofReal β = productAdv L.val := ENNReal.ofReal_toReal top
      rw [← hβ]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_le_iff₀ pos, gap_eq]
      exact finite_additive _ _ _ hf _ β ((pair_slack_iff _ _ _ _ ENNReal.toReal_nonneg).mpr
        ((pairAdv_le_productAdv ..).trans hβ.ge))
  · intro c hc
    obtain ⟨L,_,adv,Δ,_⟩ := exact_endpoint q hq q.val 2 hq₀ le_rfl (by norm_num) n hn
    have bound := hc L
    rw [adv, Δ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at bound
    exact (le_div_iff₀ pos).mpr bound |>.trans_eq (one_div _)

theorem sound_iff_liminf (L : Family) :
    Sound L ↔ ∀ P, ¬ Calibrated P → 0 < liminf (fun n => offline P (L n)) atTop := by
  constructor
  · intro h P hu
    obtain ⟨ε,hε,h⟩ := h P hu
    exact (ENNReal.ofReal_pos.mpr hε).trans_le (le_liminf_of_le (by isBoundedDefault) h)
  · intro h P hu
    obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (h P hu)
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    simpa only [ENNReal.ofReal_coe_nnreal] using (eventually_lt_of_lt_liminf hr').mono (fun _ hle => hle.le)

theorem exact_witness_factor (q : Report) (hq : q.val < 1) (b : ℝ) (hb : 0 < b)
    (n : ℕ) (hn : n ≠ 0) :
    IsLeast {α : ℝ | TablePairFactor (witness q hq b hb.le n).val q certain α} ((b+1)/b) := by
  constructor
  · apply (table_pair_iff ..).mpr
    exact fun p s _ _ => witness_factor q hq b hb n (productTree p) s
  · intro α h
    have H := (table_pair_iff ..).mp h (flat certain n) (productTree (flat q n))
      (pair_uses q certain (fun _ => Or.inr rfl)) (pair_uses q certain (fun _ => Or.inl rfl))
    rw [witness_truth, witness_attained q hq b hb.le n hn] at H
    exact (div_le_iff₀ hb).mpr H

/-- Replacing one horizon preserves the two offline limits. -/
theorem replace_horizon (L : Family) (n : ℕ) (M : Loss n) (hc : Complete L) (hs : Sound L) :
    Complete (Function.update L n M) ∧ Sound (Function.update L n M) := by
  constructor
  · intro P hP
    apply (hc P hP).congr'
    filter_upwards [eventually_gt_atTop n] with t ht
    rw [Function.update_of_ne ht.ne']
  · intro P hP
    obtain ⟨ε,hε,H⟩ := hs _ hP
    refine ⟨ε,hε,?_⟩
    filter_upwards [H,eventually_gt_atTop n] with t hb ht
    rwa [Function.update_of_ne ht.ne']

/-- At a specified positive horizon the complete and sound family can attain the
sharp comparison, while keeping its prescribed joint-law factor at every horizon. -/
theorem sharp_complete_family (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hs : Sublinear h)
    (q : Report) (hq₀ : 0 < q.val) (hq : q.val < 1) (n : ℕ) (hn : n ≠ 0) :
    let hf := endpoint_feasible q q.val hq₀.le le_rfl
    ∃ L : Family, Complete L ∧ Sound L ∧ (∀ t, JointFactor (L t).val (1+Real.exp (-h t))) ∧
      gap q certain q.val hf (L n) = (1+q.val)^n-1 ∧ productAdv (L n).val = 1 := by
  obtain ⟨M,hM,hA,hΔ,_⟩ := exact_endpoint q hq q.val (1+Real.exp (-h n)) hq₀ le_rfl
    (by linarith [Real.exp_pos (-h n)]) n hn
  obtain ⟨hc,hS⟩ := replace_horizon (score h) n M (score_complete h hh) (score_sound h hs)
  refine ⟨Function.update (score h) n M,hc,hS,?_,by simpa using hΔ,by simpa using hA⟩
  intro t
  by_cases e : t = n
  · subst t; simpa using hM
  · simpa [Function.update_of_ne e] using score_joint h t

theorem impossible_on_nonsublinear (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u v : Report)
    (hu : 0 < u.val) (hu' : u.val < 1) (hd : u ≠ v) (hs : ¬ Sublinear h) :
    ¬ PairAchievable h u v ∧ ¬ PairAdditive h u v :=
  ⟨fun H => hs ((exponent_characterization h hh u v hu hu' hd).2.mpr H),
   fun H => hs ((additive_characterization h hh u v hu hu' hd).2.mpr H)⟩

theorem four_round_example :
    (((1+(1:ℝ)/2)^4-1)⁻¹ = 16/65) ∧
      ((1-(1:ℝ)/2)^3 / ((1/2)*4) = 1/16) ∧ (1/16:ℝ) < 16/65 := by norm_num

theorem sharp_test_laws (q : Report) (f : Atom → ℝ) :
    let hf := endpoint_feasible q q.val q.2.1 le_rfl
    (∫ x, f x ∂(Ptest q).measure) = (1-q.val)*f (q,false)+q.val*f (q,true) ∧
    (∫ x, f x ∂(Utest q certain q.val hf).measure) =
      (1-q.val)*f (q,false)+q.val*f (certain,true) := by
  simp only [Atomic.integral, Pmean, Umean, alternative, base, point, bern, certain]
  exact ⟨trivial, by ring⟩

theorem finite_product_advantage {n} (u v : Report) (a : ℝ) (ha : 0 < a) (hf : Feasible u v a)
    (hn : n ≠ 0) (L : Loss n) :
    ENNReal.ofReal (gap u v a hf L) ≤ ENNReal.ofReal ((1+a)^n-1)*productAdv L.val :=
  (finite_advantage_bound u v a ha hf hn L).trans
    (mul_le_mul_of_nonneg_left (pairAdv_le_productAdv L.val u v) (by positivity))

def rescale {n} (L : Loss n) (k : ℝ) (hk : 0 ≤ k) : Loss n where
  val := fun w => k*L.val w
  measurable := measurable_const.mul L.measurable
  nonneg w := mul_nonneg hk (L.nonneg w)

theorem Atomic.iid_smul {ι} [Fintype ι] (A : Atomic ι) {n} (L : Pay n) (k : ℝ) :
    iid A.mean n (fun w => k*L w) = k*iid A.mean n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iid]
    unfold after
    simp only [ih, Atomic.mean, mul_sum]
    apply sum_congr rfl
    intro _ _
    ring

theorem rescale_gap {n} (u v : Report) (a : ℝ) (hf : Feasible u v a)
    (L : Loss n) (k : ℝ) (hk : 0 ≤ k) : gap u v a hf (rescale L k hk) = k*gap u v a hf L := by
  simp only [gap, Atomic.real_offline, rescale, Atomic.iid_smul]
  ring

theorem rescale_adv {n} (L : Loss n) (k : ℝ) (hk : 0 ≤ k) :
    productAdv (rescale L k hk).val = ENNReal.ofReal k * productAdv L.val := by
  simp only [productAdv, honest, rescale, risk_smul, ← mul_sub, ENNReal.ofReal_mul hk,
    ENNReal.mul_iSup]

theorem rescale_factor {n} {L : Loss n} {α : ℝ} (H : JointFactor L.val α) (k : ℝ) (hk : 0 ≤ k) :
    JointFactor (rescale L k hk).val α := by
  intro p s
  simpa only [rescale, risk_smul, mul_left_comm α k] using mul_le_mul_of_nonneg_left (H p s) hk

theorem factor_upper (q : Report) (hq : q.val < 1) (x : Atom) :
    factor q x ≤ 1+1/(1-q.val) := by
  have d : 0 < 1-q.val := sub_pos.mpr hq
  have leD : 1-q.val ≤ 1-min x.1.val q.val := by linarith [min_le_right x.1.val q.val]
  have hy : 0 ≤ bit x.2 := by cases x.2 <;> simp [bit]
  unfold factor
  apply add_le_add_right
  exact (div_le_div_of_nonneg_right (by linarith [x.1.2.2]) (d.le.trans leD)).trans
    (one_div_le_one_div_of_le d leD)

theorem bounded_sharp_family (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hs : Sublinear h)
    (q : Report) (hq₀ : 0 < q.val) (hq : q.val < 1) (n : ℕ) (hn : n ≠ 0) :
    let hf := endpoint_feasible q q.val hq₀.le le_rfl
    ∃ (L : Family) (k : ℝ), 0 < k ∧ Bounded L ∧ Complete L ∧ Sound L ∧
      (∀ t, JointFactor (L t).val (1+Real.exp (-h t))) ∧
      gap q certain q.val hf (L n) = k*((1+q.val)^n-1) ∧ productAdv (L n).val = ENNReal.ofReal k := by
  let b := (Real.exp (-h n))⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.exp_pos _)
  let M := witness q hq b hb.le n
  let cap := b+(1+1/(1-q.val))^n
  have capPos : 0 < cap := add_pos_of_pos_of_nonneg hb (pow_nonneg (by positivity [sub_pos.mpr hq]) _)
  let k := cap⁻¹
  have hk : 0 < k := inv_pos.mpr capPos
  let N := rescale M k hk.le
  have bound (w) : N.val w ≤ 1 := by
    apply (inv_mul_le_iff₀ capPos).mpr
    rw [mul_one]
    change b+_ ≤ b+_
    apply add_le_add_right
    calc
      _ ≤ ∏ _i : Fin n, (1+1/(1-q.val)) := prod_le_prod (fun _ _ => factor_nonneg q hq _)
        (fun _ _ => factor_upper q hq _)
      _ = _ := by simp
  have H := replace_horizon (score h) n N (score_complete h hh) (score_sound h hs)
  refine ⟨Function.update (score h) n N,k,hk,?_,H.1,H.2,?_,?_,?_⟩
  · intro t w
    by_cases e : t = n
    · subst t; simpa using bound w
    · simpa [Function.update_of_ne e] using score_bounded h t w
  · intro t
    by_cases e : t = n
    · subst t
      rw [Function.update_self]
      apply rescale_factor
      have he := Real.exp_pos (-h n)
      have eqn : (b+1)/b = 1+Real.exp (-h n) := by dsimp [b]; field_simp
      rw [← eqn]
      exact witness_factor q hq b hb n
    · simpa [Function.update_of_ne e] using score_joint h t
  · rw [Function.update_self, rescale_gap, gap_eq]
    obtain ⟨hp,hu,_⟩ := endpoint_offline q hq q.val b hq₀.le hb.le n
    rw [hp,hu]; ring
  · rw [Function.update_self, rescale_adv, (witness_advantage q hq b hb.le n hn).2, mul_one]

def TableSlack {n} (L : Pay n) (β : ℝ) := ∀ (π : JointLaw n) (p s : Tree n),
  IsTruth π.weight p → expected π p L-expected π s L ≤ β

def TablePairSlack {n} (L : Pay n) (u v : Report) (β : ℝ) :=
  ∀ (p : Word Report n) (s : Tree n), Uses u v (productTree p) → Uses u v s →
    expected (independent p) (productTree p) L-expected (independent p) s L ≤ β

theorem table_pair_slack_iff {n} (L : Pay n) (u v : Report) (β : ℝ) :
    TablePairSlack L u v β ↔ PairSlack L u v β := by
  unfold TablePairSlack PairSlack
  simp only [expected_eq_risk _ _ _ (independent_truth _)]

theorem raw_additive_characterization (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (u v : Report)
    (hu : 0 < u.val) (hu' : u.val < 1) (hd : u ≠ v) :
    (Sublinear h ↔ ∃ L : Family, Bounded L ∧ Complete L ∧ Sound L ∧
      ∀ n, TableSlack (L n).val (Real.exp (-h n))) ∧
    (Sublinear h ↔ ∃ L : Family, Complete L ∧ Sound L ∧
      ∀ᶠ n in atTop, TablePairSlack (L n).val u v (Real.exp (-h n))) := by
  have H := additive_characterization h hh u v hu hu' hd
  constructor
  · constructor
    · intro hs
      obtain ⟨L,hb,hc,hS,hA⟩ := H.1.mp hs
      refine ⟨L,hb,hc,hS,?_⟩
      intro n π p s hp
      simpa only [expected_eq_risk π p _ hp] using hA n p s
    · rintro ⟨L,_,hc,hs,ht⟩
      refine H.2.mpr ⟨L,hc,hs,Eventually.of_forall fun n => (table_pair_slack_iff ..).mp ?_⟩
      exact fun p s _ _ => ht n _ _ s (independent_truth p)
  · simpa only [table_pair_slack_iff, PairAdditive] using H.2

/-! Kernel dependency reports for all named theorems in this file. -/
#print axioms bern_mono
#print axioms bern_const
#print axioms risk_mono
#print axioms risk_const
#print axioms risk_add
#print axioms risk_smul
#print axioms risk_prod
#print axioms Atomic.integral
#print axioms iid_nonneg
#print axioms Atomic.offline_eq
#print axioms alternative_mono
#print axioms honest_cons
#print axioms honest_flat
#print axioms optimal_uses
#print axioms optimal_risk
#print axioms pair_cons
#print axioms pair_uses
#print axioms marked_mono
#print axioms marked_const
#print axioms marked_linear
#print axioms marked_honest
#print axioms best_step
#print axioms best_le_honest
#print axioms gain_continue
#print axioms finite_comparison
#print axioms finite_additive
#print axioms finite_multiplicative
#print axioms four_mean
#print axioms Pmean
#print axioms Umean
#print axioms Kmean
#print axioms point_moment
#print axioms calibrated_P
#print axioms calibrated_K
#print axioms miscalibrated_U
#print axioms iid_base_nonneg
#print axioms linear_obstruction
#print axioms factor_measurable
#print axioms factor_nonneg
#print axioms factor_truth
#print axioms factor_switch
#print axioms witness_truth
#print axioms witness_floor
#print axioms witness_slack
#print axioms witness_factor
#print axioms certain_risk
#print axioms witness_attained
#print axioms iid_witness
#print axioms endpoint_offline
#print axioms sharp_coefficient
#print axioms moment_measurable
#print axioms moment_range
#print axioms stake_range
#print axioms bet_bounds
#print axioms bet_honest
#print axioms floor_range
#print axioms scale_pos
#print axioms pool_nonneg
#print axioms pool_measurable
#print axioms score_bounded
#print axioms score_floor
#print axioms score_upper
#print axioms risk_sum
#print axioms pool_honest
#print axioms scale_budget
#print axioms score_joint
#print axioms moment_integrable
#print axioms bet_integrable
#print axioms dual_integrable
#print axioms pool_integrable
#print axioms score_integrable
#print axioms offline_score
#print axioms pool_calibrated
#print axioms score_complete
#print axioms detects
#print axioms dual_lower
#print axioms scaled_decay
#print axioms score_sound
#print axioms exponent_characterization
#print axioms additive_characterization
#print axioms report_measurable
#print axioms outcome_measurable
#print axioms report_integrable
#print axioms outcome_integrable
#print axioms discrepancy_apply
#print axioms discrepancy_cut
#print axioms discrepancy_zero
#print axioms calibrated_iff_conditional
#print axioms mass_split
#print axioms exists_truth
#print axioms weighted_risk
#print axioms expected_eq_risk
#print axioms positive_joint_tables
#print axioms truth_smul
#print axioms independent_truth
#print axioms table_pair_iff
#print axioms raw_exponent_characterization
#print axioms Atomic.real_offline
#print axioms gap_eq
#print axioms finite_factor_bound
#print axioms pairAdv_le_productAdv
#print axioms pair_slack_iff
#print axioms finite_advantage_bound
#print axioms witness_advantage
#print axioms endpoint_feasible
#print axioms exact_endpoint
#print axioms sharp_universal
#print axioms sound_iff_liminf
#print axioms exact_witness_factor
#print axioms replace_horizon
#print axioms sharp_complete_family
#print axioms impossible_on_nonsublinear
#print axioms four_round_example
#print axioms sharp_test_laws
#print axioms finite_product_advantage
#print axioms Atomic.iid_smul
#print axioms rescale_gap
#print axioms rescale_adv
#print axioms rescale_factor
#print axioms factor_upper
#print axioms bounded_sharp_family
#print axioms table_pair_slack_iff
#print axioms raw_additive_characterization

end
end Calibration
