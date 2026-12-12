import Collatz.Community.Ledger.ThreeGradeLadder
import Collatz.Community.Ledger.TriplingMinusEightReceiver

/-! # Crossed lower-arm certificate for the −8 family

For `B ≡ 10 (mod 16)` and `B ≡ −8 (mod 3^159)` the lower arm `B` merges at `T^4 B`
with the upper arm `9B''−1` of the smaller parent `B'' = (2^251·B − D)/3^159 ≈ 0.497·B`.
Word from `9B''−1`: 255 shortcut steps, 158 odd (germ −193015, −5-cycle loops, tail EEO).
Word from `B`: EOEE (one odd letter).

This serves the −8 family `B_q = 2^(H+4)·v − 6`, `B ≡ −8 (mod 3^q)` (notes n-e78c148a1a,
n-dc1176c2eb), for every `q ≥ 161`: the lower arm `B` is equivalent to the lower arm of the smaller
parent `B'' ≈ 0.497·B` (`lower_arm_below`), which lies on row 10 mod 144 and, at `3^163`, on the
explicit ray `2717887546 + 1358954496·t` (`parent_ray`). Part m-f3191c395625. -/

namespace CollatzConjecture.MinusEightCrossedLowerArm
open ThreeGradeLadder

/-- Least natural in the class `B ≡ 10 (mod 16)`, `B ≡ −8 (mod 3^159)`. -/
def b0 : ℕ := 43694900105678425248461313005980470285134100209825503761625647897325864710394
/-- `B''` at the base point. -/
def b2 : ℕ := 21711016731996786641919559689128982722488122124807605757398297001483711786042
/-- Offset: `3^159 · B'' + D = 2^251 · B`. -/
def D : ℕ := 156151189922087255597560993708124022312201001353819882137627409738339770814136898

/-- The parent attached to `B`: `B'' = b2 + 2^255 ⌊B / (16·3^159)⌋`. -/
def parent (B : ℕ) : ℕ := b2 + 2^255 * (B / (16 * 3^159))

theorem base_runs :
    shortcutStep^[4] b0 = shortcutStep^[255] (9*b2 - 1) ∧ oddc 4 b0 = 1 ∧
      oddc 255 (9*b2 - 1) = 158 := by
  decide +kernel

theorem b0_facts : b0 % 16 = 10 ∧ 3^159 ∣ b0 + 8 ∧ b0 < 16 * 3^159 ∧ 1 ≤ 9*b2 ∧
    3^159 * b2 + D = 2^251 * b0 ∧ 2*b2 < b0 := by
  refine ⟨by decide +kernel, Nat.dvd_of_mod_eq_zero (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Affine form: every member `b0 + 2^4·3^159·m` of the class. -/
theorem crossed_affine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (b0 + 2^4*3^159*m) ↔ P (9*(b2 + 2^255*m) - 1) := by
  obtain ⟨r1, r2, r3⟩ := base_runs
  have h1 := affine_run hp 4 b0 (3^159*m)
  have h2 := affine_run hp 255 (9*b2 - 1) (9*m)
  rw [r2, r1] at h1
  rw [r3] at h2
  have e1 : b0 + 2^4*3^159*m = b0 + 2^4*(3^159*m) := by ring
  have e2 : 9*(b2 + 2^255*m) - 1 = 9*b2 - 1 + 2^255*(9*m) := by
    have h1 : 1 ≤ 9*b2 := b0_facts.2.2.2.1
    have h2 : 9*(b2 + 2^255*m) = 9*b2 + 2^255*(9*m) := by ring
    rw [h2]
    generalize 2^255*(9*m) = Y
    generalize 9*b2 = Z at h1 ⊢
    omega
  have e3 : 3^1*(3^159*m) = 3^158*(9*m) := by ring
  rw [e1, e2, h1, h2, e3]

theorem class_decomp (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^159 ∣ B + 8) :
    B = b0 + 2^4*3^159*(B / (16 * 3^159)) := by
  obtain ⟨f16, f3, flt, -, -, -⟩ := b0_facts
  have m16 : B ≡ b0 [MOD 16] := by
    unfold Nat.ModEq; rw [h16, f16]
  have m3 : B ≡ b0 [MOD 3^159] := by
    have a : B + 8 ≡ b0 + 8 [MOD 3^159] :=
      (Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr f3).symm
    exact Nat.ModEq.add_right_cancel' 8 a
  have cop : Nat.Coprime 16 (3^159) := by
    exact Nat.Coprime.pow_right _ (by decide)
  have m := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨m16, m3⟩
  have hb : B % (16 * 3^159) = b0 := by
    unfold Nat.ModEq at m; rw [m]; exact Nat.mod_eq_of_lt flt
  have := Nat.mod_add_div B (16 * 3^159)
  rw [hb] at this
  have e : (2:ℕ)^4*3^159 = 16*3^159 := by norm_num
  rw [e]; exact this.symm

/-- **Crossed lower-arm certificate.** For every shortcut-invariant `P` and every
`B ≡ 10 (mod 16)` with `3^159 ∣ B + 8`, `P B ↔ P (9·B'' − 1)`, where `B'' = parent B`. -/
theorem crossed {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^159 ∣ B + 8) :
    P B ↔ P (9 * parent B - 1) := by
  have hB := class_decomp B h16 h3
  conv_lhs => rw [hB]
  exact crossed_affine hp _

/-- `B''` is affine in `B` (`3^159 B'' + D = 2^251 B`) and `2 B'' < B`. -/
theorem parent_affine (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^159 ∣ B + 8) :
    3^159 * parent B + D = 2^251 * B ∧ 2 * parent B < B := by
  have hB := class_decomp B h16 h3
  obtain ⟨-, -, -, -, f5, f6⟩ := b0_facts
  unfold parent
  set m := B / (16 * 3^159)
  constructor
  · rw [hB]
    have : 3^159 * (b2 + 2^255*m) + D = (3^159*b2 + D) + 2^251*(2^4*3^159*m) := by ring
    rw [this, f5]; ring
  · have k : 2*2^255 ≤ 2^4*3^159 := by norm_num
    have k2 : 2*(2^255*m) ≤ 2^4*3^159*m := by
      calc 2*(2^255*m) = (2*2^255)*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right m k
    rw [hB, mul_add]
    clear h3 f5 k
    generalize 2^255*m = Y at k2 ⊢
    generalize 2^4*3^159*m = Z at k2 ⊢
    omega

/-- R4 shape: `B = 2^(H+4)·v − 6` with `B ≡ −8 (mod 3^q)`, `q ≥ 159`. -/
theorem crossed_R4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (q H v : ℕ) (hq : 159 ≤ q) (hv : 0 < v) (h3 : 3^q ∣ 2^(H+4)*v - 6 + 8) :
    P (2^(H+4)*v - 6) ↔ P (9 * parent (2^(H+4)*v - 6) - 1) := by
  apply crossed hp
  · have d : 16 ∣ 2^(H+4)*v := by
      have : (2:ℕ)^(H+4) = 2^H*16 := by rw [pow_add]; norm_num
      rw [this]; exact ⟨2^H*v, by ring⟩
    have pos : 0 < 2^(H+4)*v := by positivity
    obtain ⟨w, hw⟩ := d
    rw [hw] at pos ⊢
    omega
  · exact (Nat.pow_dvd_pow 3 hq).trans h3

/-! ## The parent's shape: row `10 (mod 144)` at `3^161`, ray coordinates at `3^163` -/

theorem b0_eight : b0 + 8 = 6 * 3^159 := by decide +kernel

theorem plus_eight (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^159 ∣ B + 8) :
    B + 8 = 3^159 * (6 + 16 * (B / (16 * 3^159))) := by
  have hB := class_decomp B h16 h3
  set m := B / (16 * 3^159)
  have e : 3^159 * (6 + 16 * m) = (b0 + 8) + 2^4*3^159*m := by rw [b0_eight]; ring
  rw [e]
  clear h3
  generalize 2^4*3^159*m = X at hB
  omega

theorem cofactor_mod (B k : ℕ) (h16 : B % 16 = 10) (h3 : 3^(159+k) ∣ B + 8) :
    3^k ∣ 6 + 16 * (B / (16 * 3^159)) := by
  have h159 : 3^159 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by omega)).trans h3
  rw [plus_eight B h16 h159, pow_add] at h3
  exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h3

/-- At `3^161` the parent is a base of row `10 (mod 144)`. -/
theorem parent_row (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^161 ∣ B + 8) :
    parent B % 144 = 10 := by
  have c := cofactor_mod B 2 h16 h3
  clear h3
  rw [show (3:ℕ)^2 = 9 by norm_num] at c
  unfold parent
  generalize B / (16 * 3^159) = m at c ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = 3 + 9*k := ⟨m / 9, by omega⟩
  have e : b2 + 2^255 * (3 + 9*k) = (b2 + 3 * 2^255) + 144 * (2^251 * k) := by ring
  have r : (b2 + 3 * 2^255) % 144 = 10 := by decide +kernel
  rw [e, Nat.add_mul_mod_self_left]
  exact r

/-- At `3^163` the parent lies on the ray `(1990639, 995328, 2717887546, 1358954496)`. -/
theorem parent_ray (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^163 ∣ B + 8) :
    ∃ t, parent B = 2717887546 + 1358954496 * t := by
  have c := cofactor_mod B 4 h16 h3
  clear h3
  rw [show (3:ℕ)^4 = 81 by norm_num] at c
  unfold parent
  generalize B / (16 * 3^159) = m at c ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = 30 + 81*k := ⟨m / 81, by omega⟩
  refine ⟨1294077440023230710144016724176942272334582932281947479092973291962366 + 2^231 * k, ?_⟩
  have e1 : b2 + 2^255 * (30 + 81*k) = (b2 + 30 * 2^255) + 1358954496 * (2^231 * k) := by ring
  have e2 : b2 + 30 * 2^255 = 2717887546 + 1358954496 *
      1294077440023230710144016724176942272334582932281947479092973291962366 := by
    decide +kernel
  rw [e1, e2]; ring

/-- Landed vocabulary: with `TriplingAgreementBelowWith V P b` and the parent cheaper than `b`,
the lower arm `B` agrees with the parent `B''` itself. -/
theorem lower_arm_below {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (below : TriplingAgreementBelowWith V P b) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^161 ∣ B + 8) (budget : V (parent B) < V b) :
    P B ↔ P (parent B) := by
  have h159 : 3^159 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by norm_num)).trans h3
  have row := parent_row B h16 h3
  have pos : 0 < parent B := by clear h3 h159; omega
  have r9 : parent B % 9 = 1 := by clear h3 h159; omega
  exact (crossed hp B h16 h159).trans (below (parent B) pos r9 budget).symm

/-- Closed form: `B'' = 2^251·(B+8)/3^159 − 21446`, so `9B''−1 = 9·2^251·(B+8)/3^159 − 193015`
(germ `−193015`). Also `b2 + 21446 = 6·2^251` and `D + 2^254 = 21446·3^159`. -/
theorem constants_closed : b2 + 21446 = 6 * 2^251 ∧ D + 2^254 = 21446 * 3^159 := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem parent_closed (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^159 ∣ B + 8) :
    parent B + 21446 = 2^251 * ((B + 8) / 3^159) := by
  have hb := constants_closed.1
  rw [plus_eight B h16 h3, Nat.mul_div_cancel_left _ (by positivity)]
  clear h3
  unfold parent
  generalize B / (16 * 3^159) = m
  rw [show b2 + 2^255*m + 21446 = (b2 + 21446) + 2^255*m by ring, hb]
  ring

end CollatzConjecture.MinusEightCrossedLowerArm
