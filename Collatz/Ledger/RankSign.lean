import Collatz.Basic

/-!
# Signed recurrence on a cyclic rank set

An integral vector satisfying a rank recurrence with forcing in `[-2, 2]`
is zero or has the same strict sign at every rank. Positive weights then
give a quantitative estimate for any commuting stencil with small forcing.
-/

namespace CollatzConjecture.RankSign

variable {ι : Type*}

/-- The coefficient recurrence for a weighted shift followed by subtraction of `3I`. -/
def Recurrence (next : ι → ι) (scale J H : ι → ℤ) : Prop :=
  ∀ i, scale i * J (next i) = 3 * J i + H i

private theorem propagate {next : ι → ι} {V : ι → Prop} (i₀ : ι)
    (hreach : ∀ i, ∃ n : ℕ, next^[n] i₀ = i) (hseed : V i₀)
    (hstep : ∀ i, V i → V (next i)) : ∀ i, V i := by
  have hn (n : ℕ) : V (next^[n] i₀) := by
    induction n with
    | zero => exact hseed
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro i
  obtain ⟨n, rfl⟩ := hreach i
  exact hn n

/-- The lower bound `-3` suffices for positive sign propagation if zero entries are excluded. -/
theorem Recurrence.pos_of_forcing_ge_neg_three {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j) (hH : ∀ i, -3 ≤ H i)
    (hnonzero : ∀ i, J i ≠ 0) {i₀ : ι} (hseed : 0 < J i₀) : ∀ i, 0 < J i := by
  refine propagate (V := fun i => 0 < J i) i₀ (hcycle i₀) hseed ?_
  intro i hi
  have hp : 0 ≤ scale i * J (next i) := by
    rw [hrec i]
    have := hH i
    omega
  exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left (hscale i)).mp hp) (hnonzero _).symm

/-- Strict positivity propagates with no nonvanishing assumption at the other ranks. -/
theorem Recurrence.pos_of_forcing_ge_neg_two {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j) (hH : ∀ i, -2 ≤ H i)
    {i₀ : ι} (hseed : 0 < J i₀) : ∀ i, 0 < J i := by
  refine propagate (V := fun i => 0 < J i) i₀ (hcycle i₀) hseed ?_
  intro i hi
  have hp : 0 < scale i * J (next i) := by
    rw [hrec i]
    have := hH i
    omega
  exact (mul_pos_iff_of_pos_left (hscale i)).mp hp

/-- Small forcing leaves only the zero vector and vectors of one strict sign. -/
theorem Recurrence.sign_trichotomy {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j) (hH : ∀ i, |H i| ≤ 2) :
    (∀ i, J i = 0) ∨ (∀ i, 0 < J i) ∨ (∀ i, J i < 0) := by
  by_cases hz : ∀ i, J i = 0
  · exact Or.inl hz
  push Not at hz
  obtain ⟨i₀, hi₀⟩ := hz
  right
  rcases lt_or_gt_of_ne hi₀ with hn | hp
  · right
    have hneg : Recurrence next scale (-J) (-H) := by
      intro i
      simp only [Pi.neg_apply, mul_neg]
      rw [hrec i]
      ring
    have hbound (i : ι) : -2 ≤ (-H) i := by
      have hh := (abs_le.mp (hH i)).2
      simp only [Pi.neg_apply]
      omega
    have hr := hneg.pos_of_forcing_ge_neg_two hscale hcycle hbound (i₀ := i₀) (by simpa using hn)
    intro i
    simpa using hr i
  · exact Or.inl (hrec.pos_of_forcing_ge_neg_two hscale hcycle (fun i => (abs_le.mp (hH i)).1) hp)

/-- The linear companion with coordinate `scale i * V (next i)` at rank `i`. -/
def companion (next : ι → ι) (scale : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun V i := scale i * V (next i)
  map_add' V W := by ext i; exact mul_add (scale i) (V (next i)) (W (next i))
  map_smul' n V := by ext i; exact mul_left_comm (scale i) n (V (next i))

theorem recurrence_iff {next : ι → ι} {scale J H : ι → ℤ} :
    Recurrence next scale J H ↔ companion next scale J = (3 : ℤ) • J + H := by
  constructor
  · intro h
    ext i
    exact h i
  · intro h i
    exact congrFun h i

/-- Apply a commuting linear stencil to both the state and its forcing. -/
theorem Recurrence.map {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (T : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hcomm : ∀ V, T (companion next scale V) = companion next scale (T V)) :
    Recurrence next scale (T J) (T H) := by
  apply recurrence_iff.mpr
  rw [← hcomm, recurrence_iff.mp hrec, map_add, map_smul]

/-- Weighted evaluation of a rank vector. -/
def eval [Fintype ι] (w : ι → ℝ) (J : ι → ℤ) : ℝ := ∑ i, w i * (J i : ℝ)

/-- A positive evaluation determines the coordinate sign under small forcing. -/
theorem Recurrence.pos_of_eval_pos [Fintype ι] {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j) (hH : ∀ i, |H i| ≤ 2)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (he : 0 < eval w J) : ∀ i, 0 < J i := by
  rcases hrec.sign_trichotomy hscale hcycle hH with hz | hp | hn
  · simp [eval, hz] at he
  · exact hp
  · have hn' : eval w J ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (by exact_mod_cast (hn i).le))
    exact (not_lt_of_ge hn' he).elim

/-- The eigenweight identity turns the recurrence into a scalar equation. -/
theorem Recurrence.eval_balance [Fintype ι] {next : ι ≃ ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) {w : ι → ℝ} {eigenvalue : ℝ}
    (hcal : ∀ i, w i * (scale i : ℝ) = eigenvalue * w (next i)) :
    eval w H = (eigenvalue - 3) * eval w J := by
  have hp (i : ι) : w i * (H i : ℝ) =
      eigenvalue * (w (next i) * (J (next i) : ℝ)) - 3 * (w i * (J i : ℝ)) := by
    have hq : (scale i : ℝ) * (J (next i) : ℝ) = 3 * (J i : ℝ) + (H i : ℝ) := by
      exact_mod_cast hrec i
    linear_combination -(w i) * hq + (J (next i) : ℝ) * hcal i
  calc
    eval w H = ∑ i, (eigenvalue * (w (next i) * (J (next i) : ℝ)) - 3 * (w i * (J i : ℝ))) :=
      Finset.sum_congr rfl (fun i _ => hp i)
    _ = eigenvalue * (∑ i, w (next i) * (J (next i) : ℝ)) - 3 * eval w J := by
      rw [Finset.sum_sub_distrib, eval, Finset.mul_sum, Finset.mul_sum]
    _ = (eigenvalue - 3) * eval w J := by
      rw [Equiv.sum_comp next (fun i => w i * (J i : ℝ)), ← eval]
      ring

private theorem sum_weights_le_abs_eval [Fintype ι] {w : ι → ℝ} {J : ι → ℤ}
    (hw : ∀ i, 0 ≤ w i) (hs : (∀ i, 0 < J i) ∨ (∀ i, J i < 0)) :
    (∑ i, w i) ≤ |eval w J| := by
  rcases hs with hp | hn
  · refine le_trans (show (∑ i, w i) ≤ eval w J from ?_) (le_abs_self _)
    apply Finset.sum_le_sum
    intro i _
    have h1 : (1 : ℝ) ≤ (J i : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ J i by have := hp i; omega)
    simpa using mul_le_mul_of_nonneg_left h1 (hw i)
  · refine le_trans (show (∑ i, w i) ≤ -eval w J from ?_) (neg_le_abs _)
    rw [eval, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h1 : (1 : ℝ) ≤ -(J i : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ -J i by have := hn i; omega)
    simpa using mul_le_mul_of_nonneg_left h1 (hw i)

/-- A nonzero integral stencil with forcing at most two bounds the scalar gap. -/
theorem Recurrence.eval_gap [Fintype ι] {next : ι ≃ ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j) (hH : ∀ i, |H i| ≤ 2)
    (hnonzero : ∃ i, J i ≠ 0) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {eigenvalue : ℝ}
    (heigen : 3 ≤ eigenvalue) (hcal : ∀ i, w i * (scale i : ℝ) = eigenvalue * w (next i)) :
    (eigenvalue - 3) * (∑ i, w i) ≤ |eval w H| := by
  have hs := hrec.sign_trichotomy hscale hcycle hH
  have hn : ¬ ∀ i, J i = 0 := by
    obtain ⟨i, hi⟩ := hnonzero
    exact fun h => hi (h i)
  have hwJ := sum_weights_le_abs_eval hw (hs.resolve_left hn)
  simpa only [hrec.eval_balance hcal, abs_mul, abs_of_nonneg (sub_nonneg.mpr heigen)] using
    mul_le_mul_of_nonneg_left hwJ (sub_nonneg.mpr heigen)

/-- The gap bound in terms of a commuting stencil's evaluation multiplier. -/
theorem Recurrence.stencil_eval_gap [Fintype ι] {next : ι ≃ ι} {scale G F : ι → ℤ}
    (hrec : Recurrence next scale G F) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (T : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hcomm : ∀ V, T (companion next scale V) = companion next scale (T V))
    (hforcing : ∀ i, |(T F) i| ≤ 2) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {eigenvalue factor : ℝ}
    (heigen : 3 ≤ eigenvalue) (hcal : ∀ i, w i * (scale i : ℝ) = eigenvalue * w (next i))
    (hfactor : factor ≠ 0) (he : eval w G ≠ 0) (hTeval : ∀ V, eval w (T V) = factor * eval w V) :
    (eigenvalue - 3) * (∑ i, w i) ≤ |factor| * |eval w F| := by
  have hn : ∃ i, (T G) i ≠ 0 := by
    by_contra! hz
    have hz' : eval w (T G) = 0 := by simp [eval, hz]
    rw [hTeval] at hz'
    exact (mul_ne_zero hfactor he) hz'
  have h := (hrec.map T hcomm).eval_gap hscale hcycle hforcing hn hw heigen hcal
  simpa only [hTeval, abs_mul] using h

private def dyadicShift {k : ℕ} : (Fin (k + 1) → ℤ) →ₗ[ℤ] (Fin (k + 1) → ℤ) :=
  companion (Fin.cases (Fin.last k) Fin.castSucc) (Fin.cases 2 (fun _ => 1))

/-- Subtract the original vector from its one-rank weighted shift. -/
def dyadicDifference {k : ℕ} : (Fin (k + 1) → ℤ) →ₗ[ℤ] (Fin (k + 1) → ℤ) :=
  dyadicShift - LinearMap.id

@[simp] theorem dyadicDifference_zero {k : ℕ} (V : Fin (k + 1) → ℤ) :
    dyadicDifference V 0 = 2 * V (Fin.last k) - V 0 := by
  simp [dyadicDifference, dyadicShift, companion]

@[simp] theorem dyadicDifference_succ {k : ℕ} (V : Fin (k + 1) → ℤ) (i : Fin k) :
    dyadicDifference V i.succ = V i.castSucc - V i.succ := by
  simp [dyadicDifference, dyadicShift, companion]

theorem eval_dyadicDifference {k : ℕ} (V : Fin (k + 1) → ℤ) {ω : ℝ}
    (hω : ω ^ (k + 1) = 2) :
    eval (fun i => ω ^ i.val) (dyadicDifference V) = (ω - 1) * eval (fun i => ω ^ i.val) V := by
  have hshift : eval (fun i => ω ^ i.val) (dyadicShift V) = ω * eval (fun i => ω ^ i.val) V := by
    have htail : (∑ i : Fin k, ω ^ (i.val + 1) * (V i.castSucc : ℝ)) =
        ω * (∑ i : Fin k, ω ^ i.val * (V i.castSucc : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    change (∑ i : Fin (k + 1), ω ^ i.val * ((dyadicShift V) i : ℝ)) =
      ω * ∑ i : Fin (k + 1), ω ^ i.val * (V i : ℝ)
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [dyadicShift, companion, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero,
      Fin.cases_succ, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, pow_zero,
      one_mul, Int.cast_mul, Int.cast_ofNat]
    rw [htail, ← hω, pow_succ]
    ring
  have hsub : eval (fun i => ω ^ i.val) (dyadicDifference V) =
      eval (fun i => ω ^ i.val) (dyadicShift V) - eval (fun i => ω ^ i.val) V := by
    unfold eval
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [dyadicDifference, mul_sub]
  rw [hsub, hshift]
  ring

/-- The first difference of a binary forcing with endpoints equal to one has magnitude at most one. -/
theorem dyadicDifference_abs_le_one {k : ℕ} {F : Fin (k + 1) → ℤ}
    (hF : ∀ i, 1 ≤ F i ∧ F i ≤ 2) (h₀ : F 0 = 1) (hlast : F (Fin.last k) = 1) :
    ∀ i, |dyadicDifference F i| ≤ 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [h₀, hlast]
  · rw [dyadicDifference_succ]
    have hleft := hF j.castSucc
    have hright := hF j.succ
    exact abs_le.mpr (by omega)

/-- The second difference stays in `[-2,2]`, including the weighted wrap. -/
theorem dyadicDifference_second_abs_le_two {k : ℕ} {F : Fin (k + 2) → ℤ}
    (hF : ∀ i, 1 ≤ F i ∧ F i ≤ 2) (h₀ : F 0 = 1) (hlast : F (Fin.last (k + 1)) = 1) :
    ∀ i, |dyadicDifference (dyadicDifference F) i| ≤ 2 := by
  have hfirst := dyadicDifference_abs_le_one (k := k + 1) hF h₀ hlast
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hfirst₀ : dyadicDifference F 0 = 1 := by simp [h₀, hlast]
    have hbound : 0 ≤ dyadicDifference F (Fin.last (k + 1)) := by
      have heq : Fin.last (k + 1) = (Fin.last k).succ := rfl
      have hge := (hF (Fin.last k).castSucc).1
      have hs : F (Fin.last k).succ = 1 := heq ▸ hlast
      rw [heq, dyadicDifference_succ, hs]
      omega
    have hlast' := (abs_le.mp (hfirst (Fin.last (k + 1)))).2
    rw [dyadicDifference_zero, hfirst₀]
    exact abs_le.mpr (by omega)
  · have hleft := abs_le.mp (hfirst j.castSucc)
    have hright := abs_le.mp (hfirst j.succ)
    rw [dyadicDifference_succ]
    exact abs_le.mpr (by omega)

/-- With binary forcing and both endpoint entries one, the first two weighted differences are positive. -/
theorem Recurrence.dyadicDifference_positive {k : ℕ} {next : Fin (k + 2) → Fin (k + 2)}
    {scale G F : Fin (k + 2) → ℤ} (hrec : Recurrence next scale G F)
    (hscale : ∀ i, 0 < scale i) (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (hcomm : ∀ V, dyadicDifference (companion next scale V) = companion next scale (dyadicDifference V))
    (hF : ∀ i, 1 ≤ F i ∧ F i ≤ 2) (h₀ : F 0 = 1) (hlast : F (Fin.last (k + 1)) = 1)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 2) = 2) (hG : 0 < eval (fun i => ω ^ i.val) G) :
    (∀ i, 0 < dyadicDifference G i) ∧ (∀ i, 0 < dyadicDifference (dyadicDifference G) i) := by
  have hrec₁ := hrec.map dyadicDifference hcomm
  have hrec₂ := hrec₁.map dyadicDifference hcomm
  have hweights (i : Fin (k + 2)) : 0 ≤ ω ^ i.val := pow_nonneg (by linarith) _
  have hG₁ : 0 < eval (fun i => ω ^ i.val) (dyadicDifference G) := by
    rw [eval_dyadicDifference G hω]
    exact mul_pos (sub_pos.mpr hw) hG
  have hG₂ : 0 < eval (fun i => ω ^ i.val) (dyadicDifference (dyadicDifference G)) := by
    rw [eval_dyadicDifference (dyadicDifference G) hω]
    exact mul_pos (sub_pos.mpr hw) hG₁
  refine ⟨hrec₁.pos_of_eval_pos hscale hcycle ?_ hweights hG₁,
    hrec₂.pos_of_eval_pos hscale hcycle (dyadicDifference_second_abs_le_two hF h₀ hlast) hweights hG₂⟩
  intro i
  exact (dyadicDifference_abs_le_one hF h₀ hlast i).trans (by norm_num)

#print axioms Recurrence.pos_of_forcing_ge_neg_three
#print axioms Recurrence.pos_of_forcing_ge_neg_two
#print axioms Recurrence.sign_trichotomy
#print axioms recurrence_iff
#print axioms Recurrence.map
#print axioms Recurrence.pos_of_eval_pos
#print axioms Recurrence.eval_balance
#print axioms Recurrence.eval_gap
#print axioms Recurrence.stencil_eval_gap
#print axioms dyadicDifference_zero
#print axioms dyadicDifference_succ
#print axioms eval_dyadicDifference
#print axioms dyadicDifference_abs_le_one
#print axioms dyadicDifference_second_abs_le_two
#print axioms Recurrence.dyadicDifference_positive

end CollatzConjecture.RankSign
