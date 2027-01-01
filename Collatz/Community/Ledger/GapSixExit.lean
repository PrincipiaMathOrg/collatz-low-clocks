import Collatz.Ledger.MixedResiduesMore
import Mathlib

/-!
# Gap-six loop: exit time, exit residue and uniformity (note n-be4ec75c53)

Pair `(X, X-6)` with `X = A + U*r`, `A = 6714383384015807787014`, `U = 8862938119652501095929`.
On `X ≡ 601 (mod 1024)` ten shortcut steps send the pair to `(X', X'-6)` with
`X' = 431 + 729*(X-601)/1024` and `59*X'-643 = 729*(59*X-643)/1024` (`loop_step`).

* `loop_iff`: the loop applies iff `1024 ∣ 59*X-643` (for `X ≥ 11`).
* `iterate_loops`: if `1024^L ∣ 59X-643`, then `L` loops apply, the gap stays `6`, and
  `v(X_L) * 1024^L = 729^L * v(X)` where `v X = 59*X-643`, `X_L = T^(10L) X`.
* `exit`: with `L = ⌊ν₂(59X-643)/10⌋` all earlier stages are `601 mod 1024`,
  `ν₂(59X_L-643) < 10`, `X_L ≢ 601 (mod 1024)` and `T^(10L)(X-6) = X_L - 6`.
* `uniform`: for fixed `L` and `a < 1024`, `a ≠ 601`, the parameters `r` with exactly `L` loops
  and `X_L ≡ a (mod 1024)` form exactly one residue class mod `1024^(L+1)`.
-/

namespace CollatzConjecture.GapSixExit
open Function

private theorem step_def (n : ℕ) : shortcutStep n = if Even n then n/2 else (3*n+1)/2 := rfl

private theorem step_even {a b z : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    shortcutStep (a+b*z) = a/2+b/2*z := by
  obtain ⟨a,rfl⟩ : ∃ a', a = 2*a' := ⟨a/2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b', b = 2*b' := ⟨b/2,by omega⟩
  have e : 2*a+2*b*z = 2*(a+b*z) := by ring
  rw [e,step_def,if_pos (even_two_mul _)]
  simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] <;> ring

private theorem step_odd {a b z : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    shortcutStep (a+b*z) = (3*a+1)/2+3*b/2*z := by
  obtain ⟨a,rfl⟩ : ∃ a', a = 2*a'+1 := ⟨a/2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b', b = 2*b' := ⟨b/2,by omega⟩
  have odd : ¬Even (2*a+1+2*b*z) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨a+b*z,by ring⟩
  rw [step_def,if_neg odd]
  have e1 : 3*(2*a+1+2*b*z)+1 = 2*(3*a+2+3*b*z) := by ring
  have e2 : 3*(2*a+1)+1 = 2*(3*a+2) := by ring
  have e3 : 3*(2*b) = 2*(3*b) := by ring
  rw [e1,e2,e3]
  simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] <;> ring

theorem loop_hi (k : ℕ) : shortcutStep^[10] (601+1024*k) = 431+729*k := by
  have l1 : shortcutStep (601+1024*k) = 902+1536*k := by
    rw [step_odd (a:=601) (b:=1024) (by norm_num) (by norm_num)] <;> norm_num
  have l2 : shortcutStep (902+1536*k) = 451+768*k := by
    rw [step_even (a:=902) (b:=1536) (by norm_num) (by norm_num)] <;> norm_num
  have l3 : shortcutStep (451+768*k) = 677+1152*k := by
    rw [step_odd (a:=451) (b:=768) (by norm_num) (by norm_num)] <;> norm_num
  have l4 : shortcutStep (677+1152*k) = 1016+1728*k := by
    rw [step_odd (a:=677) (b:=1152) (by norm_num) (by norm_num)] <;> norm_num
  have l5 : shortcutStep (1016+1728*k) = 508+864*k := by
    rw [step_even (a:=1016) (b:=1728) (by norm_num) (by norm_num)] <;> norm_num
  have l6 : shortcutStep (508+864*k) = 254+432*k := by
    rw [step_even (a:=508) (b:=864) (by norm_num) (by norm_num)] <;> norm_num
  have l7 : shortcutStep (254+432*k) = 127+216*k := by
    rw [step_even (a:=254) (b:=432) (by norm_num) (by norm_num)] <;> norm_num
  have l8 : shortcutStep (127+216*k) = 191+324*k := by
    rw [step_odd (a:=127) (b:=216) (by norm_num) (by norm_num)] <;> norm_num
  have l9 : shortcutStep (191+324*k) = 287+486*k := by
    rw [step_odd (a:=191) (b:=324) (by norm_num) (by norm_num)] <;> norm_num
  have l10 : shortcutStep (287+486*k) = 431+729*k := by
    rw [step_odd (a:=287) (b:=486) (by norm_num) (by norm_num)] <;> norm_num
  have k1 : shortcutStep^[1] (601+1024*k) = 902+1536*k := by
    rw [Function.iterate_one,l1]
  have k2 : shortcutStep^[2] (601+1024*k) = 451+768*k := by
    rw [Function.iterate_succ_apply',k1,l2]
  have k3 : shortcutStep^[3] (601+1024*k) = 677+1152*k := by
    rw [Function.iterate_succ_apply',k2,l3]
  have k4 : shortcutStep^[4] (601+1024*k) = 1016+1728*k := by
    rw [Function.iterate_succ_apply',k3,l4]
  have k5 : shortcutStep^[5] (601+1024*k) = 508+864*k := by
    rw [Function.iterate_succ_apply',k4,l5]
  have k6 : shortcutStep^[6] (601+1024*k) = 254+432*k := by
    rw [Function.iterate_succ_apply',k5,l6]
  have k7 : shortcutStep^[7] (601+1024*k) = 127+216*k := by
    rw [Function.iterate_succ_apply',k6,l7]
  have k8 : shortcutStep^[8] (601+1024*k) = 191+324*k := by
    rw [Function.iterate_succ_apply',k7,l8]
  have k9 : shortcutStep^[9] (601+1024*k) = 287+486*k := by
    rw [Function.iterate_succ_apply',k8,l9]
  have k10 : shortcutStep^[10] (601+1024*k) = 431+729*k := by
    rw [Function.iterate_succ_apply',k9,l10]
  exact k10

theorem loop_lo (k : ℕ) : shortcutStep^[10] (595+1024*k) = 425+729*k := by
  have l1 : shortcutStep (595+1024*k) = 893+1536*k := by
    rw [step_odd (a:=595) (b:=1024) (by norm_num) (by norm_num)] <;> norm_num
  have l2 : shortcutStep (893+1536*k) = 1340+2304*k := by
    rw [step_odd (a:=893) (b:=1536) (by norm_num) (by norm_num)] <;> norm_num
  have l3 : shortcutStep (1340+2304*k) = 670+1152*k := by
    rw [step_even (a:=1340) (b:=2304) (by norm_num) (by norm_num)] <;> norm_num
  have l4 : shortcutStep (670+1152*k) = 335+576*k := by
    rw [step_even (a:=670) (b:=1152) (by norm_num) (by norm_num)] <;> norm_num
  have l5 : shortcutStep (335+576*k) = 503+864*k := by
    rw [step_odd (a:=335) (b:=576) (by norm_num) (by norm_num)] <;> norm_num
  have l6 : shortcutStep (503+864*k) = 755+1296*k := by
    rw [step_odd (a:=503) (b:=864) (by norm_num) (by norm_num)] <;> norm_num
  have l7 : shortcutStep (755+1296*k) = 1133+1944*k := by
    rw [step_odd (a:=755) (b:=1296) (by norm_num) (by norm_num)] <;> norm_num
  have l8 : shortcutStep (1133+1944*k) = 1700+2916*k := by
    rw [step_odd (a:=1133) (b:=1944) (by norm_num) (by norm_num)] <;> norm_num
  have l9 : shortcutStep (1700+2916*k) = 850+1458*k := by
    rw [step_even (a:=1700) (b:=2916) (by norm_num) (by norm_num)] <;> norm_num
  have l10 : shortcutStep (850+1458*k) = 425+729*k := by
    rw [step_even (a:=850) (b:=1458) (by norm_num) (by norm_num)] <;> norm_num
  have k1 : shortcutStep^[1] (595+1024*k) = 893+1536*k := by
    rw [Function.iterate_one,l1]
  have k2 : shortcutStep^[2] (595+1024*k) = 1340+2304*k := by
    rw [Function.iterate_succ_apply',k1,l2]
  have k3 : shortcutStep^[3] (595+1024*k) = 670+1152*k := by
    rw [Function.iterate_succ_apply',k2,l3]
  have k4 : shortcutStep^[4] (595+1024*k) = 335+576*k := by
    rw [Function.iterate_succ_apply',k3,l4]
  have k5 : shortcutStep^[5] (595+1024*k) = 503+864*k := by
    rw [Function.iterate_succ_apply',k4,l5]
  have k6 : shortcutStep^[6] (595+1024*k) = 755+1296*k := by
    rw [Function.iterate_succ_apply',k5,l6]
  have k7 : shortcutStep^[7] (595+1024*k) = 1133+1944*k := by
    rw [Function.iterate_succ_apply',k6,l7]
  have k8 : shortcutStep^[8] (595+1024*k) = 1700+2916*k := by
    rw [Function.iterate_succ_apply',k7,l8]
  have k9 : shortcutStep^[9] (595+1024*k) = 850+1458*k := by
    rw [Function.iterate_succ_apply',k8,l9]
  have k10 : shortcutStep^[10] (595+1024*k) = 425+729*k := by
    rw [Function.iterate_succ_apply',k9,l10]
  exact k10

def A : ℕ := 6714383384015807787014
def U : ℕ := 8862938119652501095929

/-- `v X = 59*X - 643`; it is divisible by `1024` exactly on the loop class. -/
def v (X : ℕ) : ℕ := 59 * X - 643

private theorem v_eq (X : ℕ) : v X = 59 * X - 643 := rfl

/-- One loop: ten shortcut steps on the class `601 mod 1024`. -/
theorem loop_step {X : ℕ} (hX : X % 1024 = 601) :
    shortcutStep^[10] X = 431 + 729 * (X / 1024) ∧
    shortcutStep^[10] (X - 6) = shortcutStep^[10] X - 6 ∧
    v (shortcutStep^[10] X) * 1024 = 729 * v X := by
  obtain ⟨k, rfl⟩ : ∃ k, X = 601 + 1024 * k := ⟨X / 1024, by omega⟩
  have e6 : 601 + 1024 * k - 6 = 595 + 1024 * k := by omega
  rw [e6, loop_hi, loop_lo, v_eq, v_eq]
  refine ⟨by omega, by omega, by omega⟩

theorem loop_iff {X : ℕ} (hX : 11 ≤ X) : X % 1024 = 601 ↔ 1024 ∣ v X := by
  rw [v_eq]
  omega

theorem v_pos {X : ℕ} (hX : 11 ≤ X) : 0 < v X := by
  rw [v_eq]
  omega

private theorem split_iter (L : ℕ) (x : ℕ) :
    shortcutStep^[10*(L+1)] x = shortcutStep^[10] (shortcutStep^[10*L] x) := by
  rw [show 10*(L+1) = 10 + 10*L by ring, Function.iterate_add_apply]

/-- `L` loops apply whenever `1024^L ∣ v X`. -/
theorem iterate_loops {X : ℕ} (hX : 11 ≤ X) : ∀ L, 1024 ^ L ∣ v X →
    11 ≤ shortcutStep^[10*L] X ∧
    shortcutStep^[10*L] (X - 6) = shortcutStep^[10*L] X - 6 ∧
    v (shortcutStep^[10*L] X) * 1024 ^ L = 729 ^ L * v X
  | 0, _ => by simp [hX]
  | L+1, h => by
    have hL : 1024 ^ L ∣ v X := (pow_dvd_pow 1024 (Nat.le_succ L)).trans h
    obtain ⟨h11, hgap, hv⟩ := iterate_loops hX L hL
    have hdiv : 1024 ∣ v (shortcutStep^[10*L] X) := by
      obtain ⟨m, hm⟩ := h
      have e : v (shortcutStep^[10*L] X) * 1024 ^ L = (729 ^ L * 1024 * m) * 1024 ^ L := by
        rw [hv, hm]; ring
      have e' := Nat.eq_of_mul_eq_mul_right (by positivity) e
      exact ⟨729 ^ L * m, by rw [e']; ring⟩
    obtain ⟨e1, e2, e3⟩ := loop_step ((loop_iff h11).mpr hdiv)
    refine ⟨?_, ?_, ?_⟩
    · rw [split_iter, e1]; omega
    · rw [split_iter, split_iter, hgap, e2]
    · rw [split_iter, pow_succ, pow_succ]
      calc v (shortcutStep^[10] (shortcutStep^[10*L] X)) * (1024 ^ L * 1024)
          = (v (shortcutStep^[10] (shortcutStep^[10*L] X)) * 1024) * 1024 ^ L := by ring
        _ = 729 * (v (shortcutStep^[10*L] X) * 1024 ^ L) := by rw [e3]; ring
        _ = 729 ^ L * 729 * v X := by rw [hv]; ring

/-- Stage `i < L` is still on the loop class. -/
theorem stage_loops {X : ℕ} (hX : 11 ≤ X) {i : ℕ} (h : 1024 ^ (i+1) ∣ v X) :
    shortcutStep^[10*i] X % 1024 = 601 := by
  have hi : 1024 ^ i ∣ v X := (pow_dvd_pow 1024 (Nat.le_succ i)).trans h
  obtain ⟨h11, -, hv⟩ := iterate_loops hX i hi
  apply (loop_iff h11).mpr
  obtain ⟨m, hm⟩ := h
  have e : v (shortcutStep^[10*i] X) * 1024 ^ i = (729 ^ i * 1024 * m) * 1024 ^ i := by
    rw [hv, hm]; ring
  have e' := Nat.eq_of_mul_eq_mul_right (by positivity) e
  exact ⟨729 ^ i * m, by rw [e']; ring⟩

/-- Maximal number of loops. -/
noncomputable def loops (X : ℕ) : ℕ := multiplicity 2 (v X) / 10

theorem loops_dvd (X : ℕ) : 1024 ^ loops X ∣ v X := by
  have e : (1024 : ℕ) ^ loops X = 2 ^ (10 * loops X) := by rw [pow_mul]; norm_num
  rw [e]
  exact (pow_dvd_pow 2 (Nat.mul_div_le _ 10)).trans (pow_multiplicity_dvd 2 _)

/-- Each loop removes exactly ten factors of two from `v`. -/
theorem nu_split {X : ℕ} (hX : 11 ≤ X) {L : ℕ} (h : 1024 ^ L ∣ v X) :
    multiplicity 2 (v (shortcutStep^[10 * L] X)) + 10 * L = multiplicity 2 (v X) := by
  obtain ⟨h11, -, hv⟩ := iterate_loops hX L h
  have hpos := v_pos hX
  have hposL := v_pos h11
  have h1 := congrArg (multiplicity 2) hv
  rw [Nat.multiplicity_mul hposL.ne' (by positivity),
    Nat.multiplicity_mul (by positivity) hpos.ne'] at h1
  have h2 : multiplicity 2 ((1024 : ℕ) ^ L) = 10 * L := by
    rw [show (1024 : ℕ) ^ L = 2 ^ (10 * L) by rw [pow_mul]; norm_num]
    exact Nat.multiplicity_prime_pow _
  have h3 : multiplicity 2 ((729 : ℕ) ^ L) = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    rw [Nat.two_dvd_ne_zero, Nat.pow_mod]
    norm_num
  omega

/-- `1024 ∣ v Y` iff `ν₂(v Y) ≥ 10`. -/
private theorem nu_lt {Y : ℕ} (hY : 11 ≤ Y) (h : Y % 1024 ≠ 601) : multiplicity 2 (v Y) < 10 := by
  by_contra hge
  push_neg at hge
  have hd : 2 ^ 10 ∣ v Y := (multiplicity_dvd_iff_le (v_pos hY).ne').mpr hge
  exact h ((loop_iff hY).mpr (by simpa using hd))

/-- The exit after the maximal number of loops. -/
theorem exit {X : ℕ} (hX : 11 ≤ X) :
    (∀ i < loops X, shortcutStep^[10*i] X % 1024 = 601) ∧
    multiplicity 2 (v (shortcutStep^[10 * loops X] X)) < 10 ∧
    shortcutStep^[10 * loops X] X % 1024 ≠ 601 ∧
    shortcutStep^[10 * loops X] (X - 6) = shortcutStep^[10 * loops X] X - 6 := by
  obtain ⟨h11, hgap, -⟩ := iterate_loops hX (loops X) (loops_dvd X)
  have hnu := nu_split hX (loops_dvd X)
  have hlt : multiplicity 2 (v (shortcutStep^[10 * loops X] X)) < 10 := by
    unfold loops at hnu ⊢
    omega
  refine ⟨fun i hi => stage_loops hX ((pow_dvd_pow 1024 hi).trans (loops_dvd X)), hlt, ?_, hgap⟩
  intro h601
  have hd := (loop_iff h11).mp h601
  have : 10 ≤ multiplicity 2 (v (shortcutStep^[10 * loops X] X)) :=
    (multiplicity_dvd_iff_le (v_pos h11).ne').mp (by simpa using hd)
  omega

/-! ### Uniformity of the exit residue -/

/-- The residue of `v X / 1024^L` mod `1024` forced by exit residue `a` (`361 = 729⁻¹ mod 1024`). -/
def w (L a : ℕ) : ℕ := 361 ^ L * (59 * a + 381) % 1024

private theorem inv_pow (L y : ℕ) : 361 ^ L * (729 ^ L * y) % 1024 = y % 1024 := by
  have h : 361 ^ L * 729 ^ L % 1024 = 1 := by rw [← mul_pow, Nat.pow_mod]; norm_num
  rw [← mul_assoc, Nat.mul_mod, h, one_mul, Nat.mod_mod]

private theorem key (L a y : ℕ) :
    729 ^ L * y % 1024 = (59 * a + 381) % 1024 ↔ y % 1024 = w L a := by
  constructor
  · intro h
    rw [← inv_pow L y, Nat.mul_mod, h, ← Nat.mul_mod, w]
  · intro h
    rw [Nat.mul_mod, h, w, ← Nat.mul_mod, ← mul_assoc, mul_comm (729 ^ L), mul_assoc, inv_pow]

private theorem exit_res {Y : ℕ} (hY : 11 ≤ Y) {a : ℕ} (ha : a < 1024) :
    Y % 1024 = a ↔ v Y % 1024 = (59 * a + 381) % 1024 := by
  rw [v_eq]
  omega

/-- For `a ≠ 601`: exactly `L` loops with exit residue `a` iff `v X` lies in one class
mod `1024^(L+1)`. -/
theorem exact_class {X : ℕ} (hX : 11 ≤ X) {L a : ℕ} (ha : a < 1024) (ha6 : a ≠ 601) :
    (loops X = L ∧ shortcutStep^[10 * L] X % 1024 = a) ↔
      v X % 1024 ^ (L+1) = 1024 ^ L * w L a := by
  constructor
  · rintro ⟨rfl, hres⟩
    obtain ⟨y, hy⟩ := loops_dvd X
    obtain ⟨h11, -, hv⟩ := iterate_loops hX (loops X) (loops_dvd X)
    have hvy : v (shortcutStep^[10 * loops X] X) = 729 ^ loops X * y := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 1024 ^ loops X by positivity)
      rw [hv, hy]; ring
    have hk := (exit_res h11 ha).mp hres
    rw [hvy] at hk
    rw [hy, pow_succ, Nat.mul_mod_mul_left, (key _ _ _).mp hk]
  · intro h
    have hM : 1024 ^ L ∣ v X := by
      have e := Nat.div_add_mod (v X) (1024 ^ (L+1))
      rw [h] at e
      rw [← e]
      exact Dvd.dvd.add (Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_succ L)) _) (Dvd.intro _ rfl)
    obtain ⟨y, hy⟩ := hM
    have hw : y % 1024 = w L a := by
      rw [hy, pow_succ, Nat.mul_mod_mul_left] at h
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h
    obtain ⟨h11, -, hv⟩ := iterate_loops hX L ⟨y, hy⟩
    have hvy : v (shortcutStep^[10 * L] X) = 729 ^ L * y := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 1024 ^ L by positivity)
      rw [hv, hy]; ring
    have hres : shortcutStep^[10 * L] X % 1024 = a :=
      (exit_res h11 ha).mpr (by rw [hvy]; exact (key _ _ _).mpr hw)
    refine ⟨?_, hres⟩
    have hnu := nu_split hX ⟨y, hy⟩
    have hlt := nu_lt h11 (by rw [hres]; exact ha6)
    unfold loops
    omega

/-- An affine map `r ↦ B + C*r` with `C` a unit mod `M` hits each class mod `M` on exactly one
class of `r`. -/
theorem affine_class (B C M c : ℕ) [NeZero M] (hC : Nat.Coprime C M) :
    ∃ r0, ∀ r, (B + C * r) % M = c % M ↔ r % M = r0 % M := by
  refine ⟨(((c : ZMod M) - B) * ((ZMod.unitOfCoprime C hC)⁻¹ : (ZMod M)ˣ)).val, fun r => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val,
    Units.eq_mul_inv_iff_mul_eq, ZMod.coe_unitOfCoprime]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- **Uniformity.** For fixed `L` and exit residue `a ≠ 601`, the parameters `r` for which
`X = A + U*r` makes exactly `L` loops and exits at `X_L ≡ a (mod 1024)` form exactly one
residue class mod `1024^(L+1)`. -/
theorem uniform (L a : ℕ) (ha : a < 1024) (ha6 : a ≠ 601) : ∃ r0, ∀ r,
    (loops (A + U * r) = L ∧ shortcutStep^[10 * L] (A + U * r) % 1024 = a) ↔
      r % 1024 ^ (L+1) = r0 % 1024 ^ (L+1) := by
  haveI : NeZero (1024 ^ (L+1)) := ⟨by positivity⟩
  have hC : Nat.Coprime (59 * U) (1024 ^ (L+1)) :=
    Nat.Coprime.pow_right _ (by unfold U; norm_num)
  obtain ⟨r0, hr0⟩ := affine_class (59 * A - 643) (59 * U) _ (1024 ^ L * w L a) hC
  refine ⟨r0, fun r => ?_⟩
  have hX : 11 ≤ A + U * r := le_trans (by unfold A; norm_num) (Nat.le_add_right A (U * r))
  have hv : v (A + U * r) = (59 * A - 643) + 59 * U * r := by
    rw [v_eq]; unfold A U; omega
  have hw : w L a < 1024 := Nat.mod_lt _ (by norm_num)
  have hlt : 1024 ^ L * w L a < 1024 ^ (L+1) := by
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℕ) < 1024) L]
  have e := hr0 r
  rw [Nat.mod_eq_of_lt hlt] at e
  rw [exact_class hX ha ha6, hv]
  exact e

#print axioms loop_step
#print axioms iterate_loops
#print axioms exit
#print axioms exact_class
#print axioms uniform
end CollatzConjecture.GapSixExit
