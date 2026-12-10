import Collatz.Community.Ledger.ThreeGradeLadder
import Collatz.Community.Ledger.TriplingMinusEightReceiver

/-! # −8 family lower arm: a crossed certificate at `q ≥ 55`, and variable-lap templates

Two results for the lower arm of the −8 family (`B ≡ 10 mod 16`, `B ≡ −8 mod 3^q`):
* `MinusEightCrossed51.lower_arm_below` (`q ≥ 55`, every member of the class): `P B ↔ P C`,
  `C ≈ 0.998·B` on row `10 (mod 144)`, given `Below` at `b` and the budget `V C < V b`.
  It extends `MinusEightTwoHopLowerArm.family_q110` (q ≥ 110) down to q ≥ 55.
* `MinusEightLoopTemplate.loop_template`: the lap count `k` of the `−5` cycle (`8w−5 ↦ 9w−5`)
  is a variable clock, handled by induction. `templateE0` / `templateO3` are unconditional
  `P B ↔ P C`, `C ≡ 10 (144)`, `C < B` on the unbounded classes `8^k w ≡ 7 (27)`, `k ≥ 9` and
  `8^k w ≡ 27 (81)`, `k ≥ 11`, where `B + 8 = 2·9^k·w`.
S-membership of the parents is not claimed. -/

/-! # Crossed lower-arm certificate for the −8 family at `q ≥ 55` (digit cost 51)

For `B ≡ 10 (mod 16)`, `B ≡ −8 (mod 3^53)`, the lower arm `B` merges at `T^4 B` with the upper
arm `9C−1` of `C = (2^84·B − D)/3^53 ≈ 0.998·B`. Word from `9C−1` (88 steps, 52 odd):
`OEOOOEEOEEEOEOEEEEE · (OOE)^22 · EEO` (22 laps of the `−5` cycle, tail `EEO`).
At `3^55`, `C ≡ 10 (mod 144)`, so `Below` at `C` gives `P B ↔ P C`. -/

namespace CollatzConjecture.MinusEightCrossed51
open ThreeGradeLadder

def b0 : ℕ := 116299474006080119380780330
def b2 : ℕ := 116056878683004400771792762
def D : ℕ := 2442612414558450131808370354

def parent (B : ℕ) : ℕ := b2 + 2^88 * (B / (16 * 3^53))

theorem base_runs :
    shortcutStep^[4] b0 = shortcutStep^[88] (9*b2 - 1) ∧ oddc 4 b0 = 1 ∧
      oddc 88 (9*b2 - 1) = 52 := by
  decide +kernel

theorem b0_facts : b0 % 16 = 10 ∧ 3^53 ∣ b0 + 8 ∧ b0 < 16 * 3^53 ∧ 1 ≤ 9*b2 ∧
    3^53 * b2 + D = 2^84 * b0 ∧ b2 < b0 := by
  refine ⟨by decide +kernel, Nat.dvd_of_mod_eq_zero (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem crossed_affine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (b0 + 2^4*3^53*m) ↔ P (9*(b2 + 2^88*m) - 1) := by
  obtain ⟨r1, r2, r3⟩ := base_runs
  have h1 := affine_run hp 4 b0 (3^53*m)
  have h2 := affine_run hp 88 (9*b2 - 1) (9*m)
  rw [r2, r1] at h1
  rw [r3] at h2
  have e1 : b0 + 2^4*3^53*m = b0 + 2^4*(3^53*m) := by ring
  have e2 : 9*(b2 + 2^88*m) - 1 = 9*b2 - 1 + 2^88*(9*m) := by
    have h1 : 1 ≤ 9*b2 := b0_facts.2.2.2.1
    have h2 : 9*(b2 + 2^88*m) = 9*b2 + 2^88*(9*m) := by ring
    rw [h2]
    generalize 2^88*(9*m) = Y
    generalize 9*b2 = Z at h1 ⊢
    omega
  have e3 : 3^1*(3^53*m) = 3^52*(9*m) := by ring
  rw [e1, e2, h1, h2, e3]

theorem class_decomp (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^53 ∣ B + 8) :
    B = b0 + 2^4*3^53*(B / (16 * 3^53)) := by
  obtain ⟨f16, f3, flt, -, -, -⟩ := b0_facts
  have m16 : B ≡ b0 [MOD 16] := by
    unfold Nat.ModEq; rw [h16, f16]
  have m3 : B ≡ b0 [MOD 3^53] := by
    have a : B + 8 ≡ b0 + 8 [MOD 3^53] :=
      (Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr f3).symm
    exact Nat.ModEq.add_right_cancel' 8 a
  have cop : Nat.Coprime 16 (3^53) := by
    exact Nat.Coprime.pow_right _ (by decide)
  have m := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨m16, m3⟩
  have hb : B % (16 * 3^53) = b0 := by
    unfold Nat.ModEq at m; rw [m]; exact Nat.mod_eq_of_lt flt
  have := Nat.mod_add_div B (16 * 3^53)
  rw [hb] at this
  have e : (2:ℕ)^4*3^53 = 16*3^53 := by norm_num
  rw [e]; exact this.symm

/-- **Crossed lower-arm certificate, digit cost 51.** -/
theorem crossed {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^53 ∣ B + 8) :
    P B ↔ P (9 * parent B - 1) := by
  have hB := class_decomp B h16 h3
  conv_lhs => rw [hB]
  exact crossed_affine hp _

theorem parent_affine (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^53 ∣ B + 8) :
    3^53 * parent B + D = 2^84 * B ∧ parent B < B := by
  have hB := class_decomp B h16 h3
  obtain ⟨-, -, -, -, f5, f6⟩ := b0_facts
  unfold parent
  set m := B / (16 * 3^53)
  constructor
  · rw [hB]
    have : 3^53 * (b2 + 2^88*m) + D = (3^53*b2 + D) + 2^84*(2^4*3^53*m) := by ring
    rw [this, f5]; ring
  · have k : 2^88 ≤ 2^4*3^53 := by norm_num
    have k2 : 2^88*m ≤ 2^4*3^53*m := Nat.mul_le_mul_right m k
    rw [hB]
    clear h3 f5 k
    generalize 2^88*m = Y at k2 ⊢
    generalize 2^4*3^53*m = Z at k2 ⊢
    omega

theorem b0_eight : b0 + 8 = 6 * 3^53 := by decide +kernel

theorem plus_eight (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^53 ∣ B + 8) :
    B + 8 = 3^53 * (6 + 16 * (B / (16 * 3^53))) := by
  have hB := class_decomp B h16 h3
  set m := B / (16 * 3^53)
  have e : 3^53 * (6 + 16 * m) = (b0 + 8) + 2^4*3^53*m := by rw [b0_eight]; ring
  rw [e]
  clear h3
  generalize 2^4*3^53*m = X at hB
  omega

theorem cofactor_mod (B k : ℕ) (h16 : B % 16 = 10) (h3 : 3^(53+k) ∣ B + 8) :
    3^k ∣ 6 + 16 * (B / (16 * 3^53)) := by
  have h53 : 3^53 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by omega)).trans h3
  rw [plus_eight B h16 h53, pow_add] at h3
  exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h3

/-- At `3^55` the parent is on row `10 (mod 144)`. -/
theorem parent_row (B : ℕ) (h16 : B % 16 = 10) (h3 : 3^55 ∣ B + 8) :
    parent B % 144 = 10 := by
  have c := cofactor_mod B 2 h16 h3
  clear h3
  rw [show (3:ℕ)^2 = 9 by norm_num] at c
  unfold parent
  generalize B / (16 * 3^53) = m at c ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = 3 + 9*k := ⟨m / 9, by omega⟩
  have e : b2 + 2^88 * (3 + 9*k) = (b2 + 3 * 2^88) + 144 * (2^84 * k) := by ring
  have r : (b2 + 3 * 2^88) % 144 = 10 := by decide +kernel
  rw [e, Nat.add_mul_mod_self_left]
  exact r

/-- `P B ↔ P C` for the whole class `B ≡ 10 (mod 16)`, `3^55 ∣ B + 8`, given the tripling
agreement below `b` and the budget at `C`. -/
theorem lower_arm_below {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (below : TriplingAgreementBelowWith V P b) (B : ℕ)
    (h16 : B % 16 = 10) (h3 : 3^55 ∣ B + 8) (budget : V (parent B) < V b) :
    P B ↔ P (parent B) := by
  have h53 : 3^53 ∣ B + 8 := (Nat.pow_dvd_pow 3 (by norm_num)).trans h3
  have row := parent_row B h16 h3
  have pos : 0 < parent B := by clear h3 h53; omega
  have r9 : parent B % 9 = 1 := by clear h3 h53; omega
  exact (crossed hp B h16 h53).trans (below (parent B) pos r9 budget).symm

/-- Closed form: `C + 134 = 2^84·(B+8)/3^53`. -/
theorem constants_closed : b2 + 134 = 6 * 2^84 := by decide +kernel

end CollatzConjecture.MinusEightCrossed51


/-! # Variable-lap lower-arm templates for the −8 family (window q < 55)

The lower arm `B` meets `T^4 B = T^3 (B/2 − 1)`; with `B + 8 = 2·9^k·w`, `B/2 − 1 = 9^k w − 5`
is the end of `k` laps of the `−5` cycle from `8^k w − 5`; a fixed prefix word then reaches the
parent. `loop_template` is uniform in `k` (induction on laps). -/

namespace CollatzConjecture
namespace MinusEightLoopTemplate
open ThreeGradeLadder Function

theorem sc (n : ℕ) : shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  simp only [Nat.even_iff]

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply]; exact (hp x).trans (ih _)

/-- One lap of the `−5` cycle: `8w−5 → 12w−7 → 18w−10 → 9w−5`. -/
theorem lap (w : ℕ) (hw : 1 ≤ w) : shortcutStep^[3] (8*w - 5) = 9*w - 5 := by
  have a : shortcutStep (8*w - 5) = 12*w - 7 := by rw [sc]; split <;> omega
  have b : shortcutStep (12*w - 7) = 18*w - 10 := by rw [sc]; split <;> omega
  have c : shortcutStep (18*w - 10) = 9*w - 5 := by rw [sc]; split <;> omega
  simp only [iterate_succ_apply, iterate_zero_apply, a, b, c]

/-- `k` laps: `T^(3k) (8^k w − 5) = 9^k w − 5`. -/
theorem laps (k : ℕ) : ∀ w, 1 ≤ w → shortcutStep^[3*k] (8^k*w - 5) = 9^k*w - 5 := by
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have e : 3*(k+1) = 3*k + 3 := by ring
    rw [e, iterate_add_apply]
    have e2 : 8^(k+1)*w = 8*(8^k*w) := by ring
    have hpos : 1 ≤ 8^k*w := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e2, lap _ hpos]
    have e3 : 9*(8^k*w) = 8^k*(9*w) := by ring
    rw [e3, ih _ (by omega)]
    congr 1
    ring

/-- The common tail `EEO`: for `B ≡ 10 (mod 16)`, `T^4 B = T^3 (B/2 − 1)`. -/
theorem tail (B : ℕ) (h16 : B % 16 = 10) :
    shortcutStep^[4] B = shortcutStep^[3] (B/2 - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = 16*j + 10 := ⟨B / 16, by omega⟩
  have e : (16*j+10)/2 - 1 = 8*j + 4 := by omega
  rw [e]
  have a1 : shortcutStep (16*j+10) = 8*j+5 := by rw [sc]; split <;> omega
  have a2 : shortcutStep (8*j+5) = 12*j+8 := by rw [sc]; split <;> omega
  have a3 : shortcutStep (12*j+8) = 6*j+4 := by rw [sc]; split <;> omega
  have a4 : shortcutStep (6*j+4) = 3*j+2 := by rw [sc]; split <;> omega
  have c1 : shortcutStep (8*j+4) = 4*j+2 := by rw [sc]; split <;> omega
  have c2 : shortcutStep (4*j+2) = 2*j+1 := by rw [sc]; split <;> omega
  have c3 : shortcutStep (2*j+1) = 3*j+2 := by rw [sc]; split <;> omega
  simp only [iterate_succ_apply, iterate_zero_apply, a1, a2, a3, a4, c1, c2, c3]

/-- **Variable-loop template (uniform in the lap count `k`).** Let a prefix word of length `n`
run from `z0` to `u0` (`T^n z0 = u0`, `o` odd letters). If `B + 8 = 2·9^k·w`, `B ≡ 10 (mod 16)`
and `8^k w − 5 = u0 + 3^o j`, then `P B ↔ P (z0 + 2^n j)`: the parent's word is
prefix · `(OOE)^k` · `EEO`, merging with the lower arm at `T^4 B`. -/
theorem loop_template {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (z0 u0 n o : ℕ) (hrun : shortcutStep^[n] z0 = u0) (hodd : oddc n z0 = o)
    (B k w j : ℕ) (hw : 1 ≤ w) (hB : B + 8 = 2*9^k*w) (h16 : B % 16 = 10)
    (hu : 8^k*w - 5 = u0 + 3^o*j) :
    P B ↔ P (z0 + 2^n*j) := by
  have h1 := affine_run hp n z0 j
  rw [hrun, hodd, ← hu] at h1
  have h2 := iter_iff hp (3*k) (8^k*w - 5)
  rw [laps k w hw] at h2
  have hX : B/2 - 1 = 9^k*w - 5 := by
    have : 9^k*w ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hB2 : B + 8 = 2*(9^k*w) := by rw [hB]; ring
    clear h1 h2 hu
    generalize 9^k*w = Y at this hB2 ⊢
    omega
  have h3 := iter_iff hp 3 (B/2 - 1)
  have h4 := iter_iff hp 4 B
  rw [tail B h16, hX] at h4
  rw [hX] at h3
  exact (h4.trans h3.symm).trans (h2.symm.trans h1.symm)

theorem key8 (m : ℕ) : 8*8^(9+m) ≤ 3*9^(9+m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc 8*8^(9+(m+1)) = 8*(8*8^(9+m)) := by ring
      _ ≤ 8*(3*9^(9+m)) := Nat.mul_le_mul_left 8 ih
      _ ≤ 9*(3*9^(9+m)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 3*9^(9+(m+1)) := by ring

theorem key32 (m : ℕ) : 32*8^(11+m) ≤ 9*9^(11+m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc 32*8^(11+(m+1)) = 8*(32*8^(11+m)) := by ring
      _ ≤ 8*(9*9^(11+m)) := Nat.mul_le_mul_left 8 ih
      _ ≤ 9*(9*9^(11+m)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 9*9^(11+(m+1)) := by ring

/-! ### Template E0 (even `q ≡ 6 mod 12`, prefix `EOEE`, `k = q/2`, straight) -/

theorem runE0 : shortcutStep^[4] 10 = 2 ∧ oddc 4 10 = 1 := by decide

/-- Template E0: `B + 8 = 2·9^k·w`, `w ≡ 1 (mod 8)`, `8^k w ≡ 7 (mod 27)`, `k ≥ 9`. Parent
`C = 10 + 16·(8^k w − 7)/3` is on row `10 (mod 144)`, `C < B`, and `P B ↔ P C`. -/
theorem templateE0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (B k w : ℕ) (hk : 9 ≤ k) (hw : 1 ≤ w) (hB : B + 8 = 2*9^k*w) (h16 : B % 16 = 10)
    (h27 : (8^k*w) % 27 = 7) :
    (P B ↔ P (10 + 16*((8^k*w - 7)/3))) ∧ (10 + 16*((8^k*w - 7)/3)) % 144 = 10 ∧
      10 + 16*((8^k*w - 7)/3) < B := by
  obtain ⟨r1, r2⟩ := runE0
  set X := 8^k*w with hXdef
  have hX7 : 7 ≤ X := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply loop_template hp 10 2 4 1 r1 r2 B k w _ hw hB h16
    rw [← hXdef]; omega
  · obtain ⟨i, hi⟩ : ∃ i, X = 7 + 27*i := ⟨X / 27, by omega⟩
    rw [hi, show 7 + 27*i - 7 = 3*(9*i) by omega, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · -- 16·8^k ≤ 6·9^k·... size: 16 X/3 < 2·9^k w − 18
    have key : 8*8^k ≤ 3*9^k := by
      obtain ⟨m, hm⟩ : ∃ m, k = 9 + m := ⟨k - 9, by omega⟩
      rw [hm]; exact key8 m
    have kw : 8*X ≤ 3*(9^k*w) := by
      rw [hXdef]; calc 8*(8^k*w) = (8*8^k)*w := by ring
        _ ≤ (3*9^k)*w := Nat.mul_le_mul_right w key
        _ = 3*(9^k*w) := by ring
    have hB' : B + 8 = 2*(9^k*w) := by rw [hB]; ring
    have big : 9^k*w ≥ 9^9 := le_trans (Nat.pow_le_pow_right (by norm_num) hk)
      (Nat.le_mul_of_pos_right _ hw)
    generalize 9^k*w = Y at kw hB' big
    have : 16*((X - 7)/3) ≤ 16*X/3 := by omega
    omega

/-! ### Template O3 (odd `q ≡ 3 mod 4`, prefix `EOEEOE`, `k = (q−3)/2`, straight) -/

theorem runO3 : shortcutStep^[6] 26 = 4 ∧ oddc 6 26 = 2 := by decide

/-- Template O3: `B + 8 = 2·9^k·w`, `B ≡ 10 (mod 16)`, `8^k w ≡ 27 (mod 81)`, `k ≥ 11`.
Parent `C = 26 + 64·(8^k w − 9)/9` on row `10 (mod 144)`, `C < B`, `P B ↔ P C`. -/
theorem templateO3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (B k w : ℕ) (hk : 11 ≤ k) (hw : 1 ≤ w) (hB : B + 8 = 2*9^k*w) (h16 : B % 16 = 10)
    (h81 : (8^k*w) % 81 = 27) :
    (P B ↔ P (26 + 64*((8^k*w - 9)/9))) ∧ (26 + 64*((8^k*w - 9)/9)) % 144 = 10 ∧
      26 + 64*((8^k*w - 9)/9) < B := by
  obtain ⟨r1, r2⟩ := runO3
  set X := 8^k*w with hXdef
  have hX9 : 27 ≤ X := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply loop_template hp 26 4 6 2 r1 r2 B k w _ hw hB h16
    rw [← hXdef]; omega
  · obtain ⟨i, hi⟩ : ∃ i, X = 27 + 81*i := ⟨X / 81, by omega⟩
    rw [hi, show 27 + 81*i - 9 = 9*(2 + 9*i) by omega, Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · have key : 32*8^k ≤ 9*9^k := by
      obtain ⟨m, hm⟩ : ∃ m, k = 11 + m := ⟨k - 11, by omega⟩
      rw [hm]; exact key32 m
    have kw : 32*X ≤ 9*(9^k*w) := by
      rw [hXdef]; calc 32*(8^k*w) = (32*8^k)*w := by ring
        _ ≤ (9*9^k)*w := Nat.mul_le_mul_right w key
        _ = 9*(9^k*w) := by ring
    have hB' : B + 8 = 2*(9^k*w) := by rw [hB]; ring
    have big : 9^k*w ≥ 9^11 := le_trans (Nat.pow_le_pow_right (by norm_num) hk)
      (Nat.le_mul_of_pos_right _ hw)
    generalize 9^k*w = Y at kw hB' big
    omega

end MinusEightLoopTemplate
end CollatzConjecture
