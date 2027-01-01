import Mathlib
import Collatz.Community.Ledger.TaoGeoPaths
import Collatz.Community.Ledger.TaoFourierLink

/-! # The Syracuse random variable and its spectral estimates (Tao §6, Fourier part)

`Xn n w` is Tao's `X_k = Σ_j 3^{j-1} 2^{-a_{[1,j]}} mod 3^n` read off a history `w`; `lw n j` is the
law of `X_j`. `cs_eq_Sv` identifies its character sums with the recursion `Sv` of `TaoFourierLink`,
and `high_freq` bounds them at every frequency `ξ` with `3^m ξ ≠ 0` by the decay at conductor
level (`Schi n' ξ'`, `ξ'` a unit). `plancherel` is Plancherel on `ZMod N`. -/

namespace CollatzConjecture.TaoGeo
open Real Classical CollatzConjecture.TaoFourier CollatzConjecture.TaoCosine

instance (n : ℕ) : NeZero (3 ^ n) := ⟨by positivity⟩

/-! ### `eM` and the finite Fourier transform -/

lemma eM_eq {M : ℕ} [NeZero M] (z : ZMod M) : eM z = ZMod.stdAddChar (-z) := by
  have h : ZMod.stdAddChar (-z) * ZMod.stdAddChar z = (1 : ℂ) := by
    rw [← AddChar.map_add_eq_mul]; simp
  have h2 : eM z * ZMod.stdAddChar z = (1 : ℂ) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    unfold eM; rw [← Complex.exp_add]
    rw [← Complex.exp_zero]; congr 1; push_cast; ring
  have hz : ZMod.stdAddChar z ≠ (0 : ℂ) := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  exact mul_right_cancel₀ hz (h2.trans h.symm)

lemma eM_zero {M : ℕ} [NeZero M] : eM (0 : ZMod M) = 1 := by rw [eM_eq]; simp

lemma eM_int {M : ℕ} [NeZero M] (z : ℤ) :
    eM (z : ZMod M) = Complex.exp (-(2 * π * Complex.I * z / M)) := by
  rw [eM_eq, show -((z : ℤ) : ZMod M) = ((-z : ℤ) : ZMod M) by push_cast; rfl, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

open ZMod in
/-- Plancherel on `ZMod N`. -/
lemma plancherel {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∑ k, ‖dft Φ k‖ ^ 2 = N * ∑ j, ‖Φ j‖ ^ 2 := by
  have h : ∑ k, dft Φ k * (starRingEnd ℂ) (dft Φ k) = N * ∑ j, Φ j * (starRingEnd ℂ) (Φ j) := by
    have e1 : ∀ k, (starRingEnd ℂ) (dft Φ k) =
        ∑ j, stdAddChar (j * k) * (starRingEnd ℂ) (Φ j) := fun k => by
      rw [dft_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
    simp_rw [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : ∑ k, dft Φ k * (stdAddChar (j * k) * (starRingEnd ℂ) (Φ j)) =
        dft (dft Φ) (-j) * (starRingEnd ℂ) (Φ j) := by
      rw [dft_apply (dft Φ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, show -(k * -j) = j * k by ring]; ring
    rw [e2, dft_dft]; simp only [neg_neg, smul_eq_mul]; ring
  have h2 : ((∑ k, ‖dft Φ k‖ ^ 2 : ℝ) : ℂ) = ((N * ∑ j, ‖Φ j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    push_cast at h; exact h
  exact_mod_cast h2

/-! ### The Syracuse variable -/

variable (n : ℕ)

lemma hf_two (b : ℕ) : hf n ^ b * 2 ^ b = 1 := by
  rw [← mul_pow, mul_comm, two_mul_hf, one_pow]

/-- `X_k mod 3^n` read off the history (newest first). -/
noncomputable def Xn (w : List ℕ) : ZMod (3 ^ n) := hf n ^ w.sum * (Nn w : ZMod (3 ^ n))

lemma Xn_cons (b : ℕ) (h : List ℕ) :
    Xn n (b :: h) = Xn n h + 3 ^ h.length * hf n ^ (h.sum + b) := by
  unfold Xn; simp only [List.sum_cons, Nn]; push_cast
  have := hf_two n b
  rw [pow_add, pow_add]
  linear_combination (hf n ^ h.sum * (Nn h : ZMod (3 ^ n))) * this

lemma Xn_append (w : List ℕ) : ∀ v : List ℕ,
    Xn n (v ++ w) = Xn n w + 3 ^ w.length * hf n ^ w.sum * Xn n v := by
  intro v
  induction v with
  | nil => simp [Xn, Nn]
  | cons b v ih =>
    rw [List.cons_append, Xn_cons, ih, Xn_cons]
    simp only [List.length_append, List.sum_append]; ring

/-- Law of `X_j` on `ZMod (3^n)`. -/
noncomputable def lw (j : ℕ) (Z : ZMod (3 ^ n)) : ℝ :=
  GE j (fun v => if Xn n v = Z then 1 else 0) []

lemma ind_abs (P : Prop) [Decidable P] : |if P then (1:ℝ) else 0| ≤ 1 := by split_ifs <;> simp

/-- Expectations of functions of `X_j` are integrals against `lw`. -/
lemma GE_law (j : ℕ) (f : ZMod (3 ^ n) → ℝ) :
    GE j (fun v => f (Xn n v)) [] = ∑ Z, lw n j Z * f Z := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ Z, |f Z| ≤ C := ⟨∑ Z, |f Z|, fun Z =>
    Finset.single_le_sum (f := fun Z => |f Z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Z)⟩
  have e : ∀ v, f (Xn n v) = ∑ Z, f Z * (if Xn n v = Z then 1 else 0) := fun v => by simp
  simp_rw [e]
  rw [GE_sum (C := C) _ (fun Z _ v _ => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (ind_abs _)).trans (hC Z))]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [GE_smul, mul_comm]; rfl

lemma lw_nonneg (j : ℕ) (Z : ZMod (3 ^ n)) : 0 ≤ lw n j Z := by
  have := GE_mono (k := j) (C := 1) (F := fun _ => 0) (G := fun v => if Xn n v = Z then 1 else 0)
    (fun _ _ => by simp) (fun _ _ => ind_abs _) (fun _ _ => by split_ifs <;> norm_num)
  rwa [GE_const] at this

lemma lw_sum (j : ℕ) : ∑ Z, lw n j Z = 1 := by
  have := GE_law n j (fun _ => 1)
  rw [GE_const] at this; simpa using this.symm

lemma lw_le_one (j : ℕ) (Z : ZMod (3 ^ n)) : lw n j Z ≤ 1 := by
  rw [← lw_sum n j]
  exact Finset.single_le_sum (fun Z _ => lw_nonneg n j Z) (Finset.mem_univ Z)

/-- First-step recursion for integrals against the law. -/
lemma lw_succ (j : ℕ) (g : ZMod (3 ^ n) → ℂ) :
    ∑ Z, (lw n (j + 1) Z : ℂ) * g Z =
      ∑' b : ℕ, (gw b : ℂ) * ∑ Z, (lw n j Z : ℂ) * g (hf n ^ b * (1 + 3 * Z)) := by
  have e1 : ∀ Z, lw n (j + 1) Z = Eg fun b => ∑ Z', lw n j Z' *
      (if hf n ^ b * (1 + 3 * Z') = Z then 1 else 0) := fun Z => by
    unfold lw; simp only [GE]; congr 1; funext b
    rw [GE_shift]
    refine Eq.trans ?_ (GE_law n j (fun Z' => if hf n ^ b * (1 + 3 * Z') = Z then 1 else 0))
    congr 1; funext l
    rw [Xn_append]
    have : Xn n [b] = hf n ^ b := by simp [Xn, Nn]
    rw [this]; simp only [List.length_singleton, List.sum_singleton, pow_one]
    rw [show hf n ^ b + 3 * hf n ^ b * Xn n l = hf n ^ b * (1 + 3 * Xn n l) by ring]
  have hs : ∀ Z, Summable fun b : ℕ => ((gw b * ∑ Z', lw n j Z' *
      (if hf n ^ b * (1 + 3 * Z') = Z then 1 else 0) : ℝ) : ℂ) * g Z := fun Z => by
    refine Summable.mul_right _ (Complex.ofRealCLM.summable (summable_gw (C := 1) fun b _ => ?_))
    rw [abs_of_nonneg (Finset.sum_nonneg fun Z' _ => mul_nonneg (lw_nonneg n j Z')
      (by split_ifs <;> norm_num))]
    exact (Finset.sum_le_sum fun Z' _ => mul_le_of_le_one_right (lw_nonneg n j Z')
      (by split_ifs <;> norm_num)).trans (lw_sum n j).le
  calc _ = ∑ Z, ∑' b : ℕ, ((gw b * ∑ Z', lw n j Z' *
      (if hf n ^ b * (1 + 3 * Z') = Z then 1 else 0) : ℝ) : ℂ) * g Z := by
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [e1, tsum_mul_right]; unfold Eg; rw [Complex.ofReal_tsum]
    _ = ∑' b : ℕ, ∑ Z, ((gw b * ∑ Z', lw n j Z' *
      (if hf n ^ b * (1 + 3 * Z') = Z then 1 else 0) : ℝ) : ℂ) * g Z :=
        (Summable.tsum_finsetSum fun Z _ => hs Z).symm
    _ = _ := by
        congr 1; funext b
        push_cast
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z' _ => ?_
        rw [Finset.sum_eq_single (hf n ^ b * (1 + 3 * Z'))
          (fun Z _ hZ => by rw [if_neg (Ne.symm hZ)]; simp) (by simp), if_pos rfl]
        simp

/-- The character sums of the law are Tao's `S_χ` recursion. -/
theorem cs_eq_Sv (ξ : ZMod (3 ^ n)) : ∀ (j : ℕ) (x : ZMod (3 ^ n)),
    ∑ Z, (lw n j Z : ℂ) * eM (ξ * (x * Z)) = Sv n ξ j x := by
  intro j
  induction j with
  | zero =>
    intro x
    have : ∀ Z, lw n 0 Z = if (0 : ZMod (3 ^ n)) = Z then 1 else 0 := fun Z => by
      simp [lw, GE, Xn, Nn]
    have h0 : ∀ Z, (lw n 0 Z : ℂ) * eM (ξ * (x * Z)) = if (0 : ZMod (3 ^ n)) = Z then 1 else 0 :=
      fun Z => by
        rw [this]; split_ifs with h
        · subst h; simp [eM_zero]
        · simp
    rw [Finset.sum_congr rfl (fun Z _ => h0 Z), Finset.sum_ite_eq]
    simp [Sv]
  | succ j ih =>
    intro x
    rw [lw_succ n j (fun Z => eM (ξ * (x * Z))), Sv]
    have hterm : ∀ b : ℕ, (gw b : ℂ) * ∑ Z, (lw n j Z : ℂ) * eM (ξ * (x * (hf n ^ b * (1 + 3 * Z)))) =
        (gw b : ℂ) * (eM (ξ * (x * hf n ^ b)) * Sv n ξ j (3 * x * hf n ^ b)) := fun b => by
      congr 1
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [show ξ * (x * (hf n ^ b * (1 + 3 * Z))) =
        ξ * (x * hf n ^ b) + ξ * (3 * x * hf n ^ b * Z) by ring, eM_add]; ring
    simp_rw [hterm]
    have hsum : Summable fun b : ℕ =>
        (gw b : ℂ) * (eM (ξ * (x * hf n ^ b)) * Sv n ξ j (3 * x * hf n ^ b)) := by
      refine Summable.of_norm_bounded (g := gw) hasSum_gw.summable fun b => ?_
      rw [norm_mul, norm_mul, norm_eM, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gw_nonneg b)]
      exact mul_le_of_le_one_right (gw_nonneg b) (Sv_norm_le n ξ j _)
    rw [hsum.tsum_eq_zero_add]
    simp only [gw, if_true, Complex.ofReal_zero, zero_mul, zero_add]
    congr 1

/-! ### Reducing a character to its conductor -/

/-- One integer represents `1/2` at all levels `≤ N`. -/
lemma hf_lift (N : ℕ) : ∃ H : ℕ, ∀ m ≤ N, hf m = (H : ZMod (3 ^ m)) := by
  have hodd : 2 ∣ 3 ^ N + 1 := by
    have : Odd (3 ^ N) := (by decide : Odd 3).pow
    exact (this.add_odd odd_one).two_dvd
  obtain ⟨H, hH⟩ := hodd
  refine ⟨H, fun m hm => ?_⟩
  have h2 : (2 : ZMod (3 ^ m)) * (H : ZMod (3 ^ m)) = 1 := by
    have h3 := congrArg (fun x : ℕ => (x : ZMod (3 ^ m))) hH
    push_cast at h3
    have h4 : (3 : ZMod (3 ^ m)) ^ N = 0 := by
      have : ((3 ^ m : ℕ) : ZMod (3 ^ m)) = 0 := ZMod.natCast_self _
      push_cast at this
      rw [show N = m + (N - m) by omega, pow_add, this, zero_mul]
    rw [h4, zero_add] at h3; exact h3.symm
  calc hf m = hf m * (2 * (H : ZMod (3 ^ m))) := by rw [h2, mul_one]
    _ = (2 * hf m) * (H : ZMod (3 ^ m)) := by ring
    _ = _ := by rw [two_mul_hf, one_mul]

/-- `Sv` depends only on the phase; phases divisible by `3^t` live on the lower level. -/
lemma Sv_transfer (n' t : ℕ) (ξ : ZMod (3 ^ (n' + t))) (ξ' : ZMod (3 ^ n')) :
    ∀ (j : ℕ) (x : ZMod (3 ^ (n' + t))) (x' : ZMod (3 ^ n')) (z : ℤ),
      ξ * x = ((3 ^ t * z : ℤ) : ZMod (3 ^ (n' + t))) → ξ' * x' = (z : ZMod (3 ^ n')) →
      Sv (n' + t) ξ j x = Sv n' ξ' j x' := by
  obtain ⟨H, hH⟩ := hf_lift (n' + t)
  have h1 := hH (n' + t) le_rfl
  have h2 := hH n' (by omega)
  have hE : ∀ z : ℤ, eM ((3 ^ t * z : ℤ) : ZMod (3 ^ (n' + t))) = eM (z : ZMod (3 ^ n')) := fun z => by
    rw [eM_int, eM_int]; congr 2; push_cast; rw [pow_add]; field_simp
  intro j
  induction j with
  | zero => intro x x' z _ _; simp only [Sv]
  | succ j ih =>
    intro x x' z hx hx'
    simp only [Sv]
    refine tsum_congr fun a => ?_
    have p1 : ξ * (x * hf (n' + t) ^ (a + 1)) = ((3 ^ t * (z * H ^ (a + 1)) : ℤ) : ZMod _) := by
      rw [h1, ← mul_assoc, hx]; push_cast; ring
    have p2 : ξ' * (x' * hf n' ^ (a + 1)) = ((z * H ^ (a + 1) : ℤ) : ZMod _) := by
      rw [h2, ← mul_assoc, hx']; push_cast; ring
    rw [p1, p2, hE]
    rw [ih (3 * x * hf (n' + t) ^ (a + 1)) (3 * x' * hf n' ^ (a + 1)) (3 * (z * H ^ (a + 1)))
      (by rw [show ξ * (3 * x * hf (n' + t) ^ (a + 1)) = 3 * (ξ * (x * hf (n' + t) ^ (a + 1))) by ring,
        p1]; push_cast; ring)
      (by rw [show ξ' * (3 * x' * hf n' ^ (a + 1)) = 3 * (ξ' * (x' * hf n' ^ (a + 1))) by ring,
        p2]; push_cast; ring)]

/-- Steps beyond the modulus are invisible. -/
lemma Sv_trunc (ξ : ZMod (3 ^ n)) (e : ℕ) : ∀ (j : ℕ) (x : ZMod (3 ^ n)), 3 ^ j * x = 0 →
    Sv n ξ (j + e) x = Sv n ξ j x := by
  intro j
  induction j with
  | zero =>
    intro x hx
    rw [pow_zero, one_mul] at hx; subst hx
    rw [← cs_eq_Sv, ← cs_eq_Sv]
    simp only [zero_mul, mul_zero, eM_zero, mul_one]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, lw_sum, lw_sum]
  | succ j ih =>
    intro x hx
    rw [show j + 1 + e = (j + e) + 1 by omega]
    simp only [Sv]
    refine tsum_congr fun a => ?_
    rw [ih _ (by
      rw [show (3 : ZMod (3 ^ n)) ^ j * (3 * x * hf n ^ (a + 1)) =
        3 ^ (j + 1) * x * hf n ^ (a + 1) by ring, hx, zero_mul])]

/-- **High frequencies decay**: if `3^m ξ ≠ 0` in `ℤ/3ⁿ`, the character sum seen after `i ≤ m`
steps is bounded through Prop 1.17 at some level `n' > m - i`. -/
theorem high_freq {δ : ℝ} {i j m l : ℕ} (hn : i + j = n) (him : i ≤ m)
    (hδ : ∀ n' (ξ' : ZMod (3 ^ n')), m - i < n' → IsUnit ξ' → ‖Schi n' ξ'‖ ≤ δ)
    (ξ : ZMod (3 ^ n)) (hξ : (3 : ZMod (3 ^ n)) ^ m * ξ ≠ 0) :
    ‖Sv n ξ j (3 ^ i * hf n ^ l)‖ ≤ δ := by
  have hv : ξ.val ≠ 0 := fun h => hξ (by
    rw [(ZMod.val_eq_zero ξ).mp h, mul_zero])
  obtain ⟨s, q, hq, hsq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv 3 (by norm_num)
  have hξe : ξ = ((3 ^ s * q : ℕ) : ZMod (3 ^ n)) := by rw [← hsq, ZMod.natCast_zmod_val]
  have hsm : s + m < n := by
    by_contra hc
    apply hξ
    have h0 : (3 : ZMod (3 ^ n)) ^ n = 0 := by
      have : ((3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := ZMod.natCast_self _
      push_cast at this; exact this
    rw [hξe]; push_cast
    rw [← mul_assoc, ← pow_add, show m + s = n + (s + m - n) by omega, pow_add, h0]; ring
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + (s + i) := ⟨n - (s + i), by omega⟩
  subst hn'
  have hu : IsUnit ((q : ZMod (3 ^ n')) * hf n' ^ l) := by
    refine IsUnit.mul ?_ ((Units.isUnit _).pow l)
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hq).symm
  have hlift : ∃ z : ℤ, ((q : ZMod (3 ^ (n' + (s + i)))) * hf (n' + (s + i)) ^ l) = z ∧
      (q : ZMod (3 ^ n')) * hf n' ^ l = z := by
    obtain ⟨H, hH⟩ := hf_lift (n' + (s + i))
    refine ⟨q * H ^ l, ?_, ?_⟩
    · rw [hH _ le_rfl]; push_cast; rfl
    · rw [hH n' (by omega)]; push_cast; rfl
  obtain ⟨z, hz1, hz2⟩ := hlift
  rw [Sv_transfer n' (s + i) ξ ((q : ZMod (3 ^ n')) * hf n' ^ l) j _ 1 z
    (by rw [hξe]; push_cast; rw [← hz1]; ring) (by rw [mul_one, hz2])]
  have hj : j = n' + s := by omega
  rw [hj, Sv_trunc n' _ s n' 1 (by
    have : ((3 ^ n' : ℕ) : ZMod (3 ^ n')) = 0 := ZMod.natCast_self _
    push_cast at this; rw [this, zero_mul])]
  exact hδ n' _ (by omega) hu

end CollatzConjecture.TaoGeo
