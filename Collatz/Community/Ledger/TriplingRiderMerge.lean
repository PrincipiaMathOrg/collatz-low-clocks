import Mathlib
import Collatz.Community.Ledger.TriplingSecondOddRunCutoff
import Collatz.Community.Ledger.TriplingEighteenStepMerge

/-! # Merge identity: `-17`-cycle rider with second rise meets a `-5`-cycle rider
((3;0,3) `H = 4`, phase `r = 0`; Theorem A of n-d07013d94c, part lean-c681a4b775ad).

`T` is the shortcut map. (a) `T^[3] (8a-7) = 9a-7`; (b) `T^[2] ((z-2)/3) = z/4` for
`z ≡ 8 (mod 12)`; (c) `T^[11] (2^11 a - 17) = 3^7 a - 17`; (d) the merge
`T^[3k+J+3] (2^(3k) 3^(7n+3-2k) μ - 7) = T^[11n+J+3] (2^(11n) 81 μ - 17) = (3^J t - 1)/4`;
(e) the size bound `38 Q < B` for `k = (7n+3)/2`, `n ≥ 11`. -/

namespace CollatzConjecture
namespace TriplingRiderMerge

open Function

/-- The shortcut map, as written in the task. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_eq : T = shortcutStep := by
  funext x
  rw [TriplingEighteenStepMerge.sstep]
  rfl

/-- (a) Three steps along the `-5` cycle. -/
theorem rule_a (a : ℕ) (ha : 1 ≤ a) : T^[3] (8*a - 7) = 9*a - 7 := by
  have h1 : T (8*a - 7) = 12*a - 10 := by unfold T; split_ifs <;> omega
  have h2 : T (12*a - 10) = 6*a - 5 := by unfold T; split_ifs <;> omega
  have h3 : T (6*a - 5) = 9*a - 7 := by unfold T; split_ifs <;> omega
  show T (T (T (8*a - 7))) = 9*a - 7
  rw [h1, h2, h3]

/-- (b) Halving then one odd step. -/
theorem rule_b (z : ℕ) (hz : z % 12 = 8) : T^[2] ((z - 2)/3) = z/4 := by
  have h1 : T ((z - 2)/3) = (z - 2)/6 := by unfold T; split_ifs <;> omega
  have h2 : T ((z - 2)/6) = z/4 := by unfold T; split_ifs <;> omega
  show T (T ((z - 2)/3)) = z/4
  rw [h1, h2]

/-- (c) One lap of the `-17` cycle. -/
theorem rule_c (a : ℕ) (ha : 1 ≤ a) : T^[11] (2^11*a - 17) = 3^7*a - 17 := by
  have s1 : T (2048*a - 17) = 3072*a - 25 := by unfold T; split_ifs <;> omega
  have s2 : T (3072*a - 25) = 4608*a - 37 := by unfold T; split_ifs <;> omega
  have s3 : T (4608*a - 37) = 6912*a - 55 := by unfold T; split_ifs <;> omega
  have s4 : T (6912*a - 55) = 10368*a - 82 := by unfold T; split_ifs <;> omega
  have s5 : T (10368*a - 82) = 5184*a - 41 := by unfold T; split_ifs <;> omega
  have s6 : T (5184*a - 41) = 7776*a - 61 := by unfold T; split_ifs <;> omega
  have s7 : T (7776*a - 61) = 11664*a - 91 := by unfold T; split_ifs <;> omega
  have s8 : T (11664*a - 91) = 17496*a - 136 := by unfold T; split_ifs <;> omega
  have s9 : T (17496*a - 136) = 8748*a - 68 := by unfold T; split_ifs <;> omega
  have s10 : T (8748*a - 68) = 4374*a - 34 := by unfold T; split_ifs <;> omega
  have s11 : T (4374*a - 34) = 2187*a - 17 := by unfold T; split_ifs <;> omega
  rw [show (2:ℕ)^11*a - 17 = 2048*a - 17 by norm_num, show (3:ℕ)^7*a - 17 = 2187*a - 17 by norm_num]
  rw [iterate_succ_apply, s1, iterate_succ_apply, s2, iterate_succ_apply, s3,
    iterate_succ_apply, s4, iterate_succ_apply, s5, iterate_succ_apply, s6,
    iterate_succ_apply, s7, iterate_succ_apply, s8, iterate_succ_apply, s9,
    iterate_succ_apply, s10, iterate_succ_apply, s11, iterate_zero_apply]

/-- Iterating a lap rule `T^[p] (q a - d) = s a - d`. -/
theorem lap_iter {p q s d : ℕ} (hq : 0 < q) (hs : 0 < s)
    (lap : ∀ a, 1 ≤ a → T^[p] (q*a - d) = s*a - d) :
    ∀ k c, 1 ≤ c → T^[p*k] (q^k*c - d) = s^k*c - d := by
  intro k
  induction k with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hc
    have hpos : 0 < q^k*c := Nat.mul_pos (pow_pos hq k) hc
    have hsc : 0 < s*c := Nat.mul_pos hs hc
    rw [show p*(k+1) = p*k + p by ring, iterate_add_apply,
      show q^(k+1)*c = q*(q^k*c) by ring, lap (q^k*c) (by omega),
      show s*(q^k*c) = q^k*(s*c) by ring, ih (s*c) (by omega)]
    congr 1
    ring

/-- (d) **The merge.** Both riders reach `(3^J t - 1)/4` after the stated numbers of steps. -/
theorem merge {n J t mu k : ℕ} (_hJ : 1 ≤ J) (hmu : mu % 2 = 1) (ht : t % 2 = 1)
    (heq : 2^(J+1)*t + 15 = 3^(7*n+4)*mu) (h4 : 4 ∣ 3^J*t - 1) (hk : 2*k ≤ 7*n+3) :
    T^[3*k + J + 3] (2^(3*k) * 3^(7*n+3-2*k) * mu - 7) =
        T^[11*n + J + 3] (2^(11*n) * 81 * mu - 17) ∧
      T^[11*n + J + 3] (2^(11*n) * 81 * mu - 17) = (3^J*t - 1)/4 := by
  have hmu1 : 1 ≤ mu := by omega
  have h3t : 3 ∣ t := by
    have h1 : 3 ∣ 2^(J+1)*t + 15 := by
      rw [heq]
      exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
    have h2 : 3 ∣ 2^(J+1)*t := by omega
    exact (Nat.Coprime.pow_right (J+1) (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h2
  obtain ⟨t', rfl⟩ := h3t
  have ht' : 1 ≤ t' := by omega
  obtain ⟨w, hw⟩ := h4
  have htarget : (3^J*(3*t') - 1)/4 = w := by rw [hw]; omega
  rw [htarget]
  have hA : 0 < 2^J*t' := Nat.mul_pos (by positivity) ht'
  have hB : 0 < 3^J*t' := Nat.mul_pos (by positivity) ht'
  have e4 : 2^J*(3*t') = 3*(2^J*t') := by ring
  have e6 : 3^J*(3*t') = 3*(3^J*t') := by ring
  have heq' : 6*(2^J*t') + 15 = 3*(3^(7*n+3)*mu) := by
    have e1 : 2^(J+1)*(3*t') = 6*(2^J*t') := by ring
    have e2 : 3^(7*n+4)*mu = 3*(3^(7*n+3)*mu) := by ring
    rw [e1, e2] at heq
    exact heq
  -- the `-17` rider
  have hR : T^[11*n + J + 3] (2^(11*n) * 81 * mu - 17) = w := by
    have laps := lap_iter (p := 11) (q := 2^11) (s := 3^7) (d := 17) (by positivity)
      (by positivity) rule_c n (81*mu) (by omega)
    have s1 : T (6*(2^J*t') + 15 - 17) = 2^J*(3*t') - 1 := by
      unfold T; split_ifs <;> omega
    have s2 : T^[J] (2^J*(3*t') - 1) = 3^J*(3*t') - 1 := by
      rw [T_eq]; exact TriplingSecondOddRunCutoff.shortcut_oddRun J (3*t') (by omega)
    have s3 : T^[2] (4*w) = w := by
      rw [T_eq, show (4:ℕ)*w = 2^2*w by norm_num]
      exact TriplingSecondOddRunCutoff.shortcut_halvings 2 w
    rw [show 11*n + J + 3 = 2 + (J + (1 + 11*n)) by ring, iterate_add_apply, iterate_add_apply,
      iterate_add_apply, (show (2:ℕ)^(11*n) * 81 * mu = (2^11)^n * (81*mu) by rw [pow_mul]; ring), laps,
      (show ((3:ℕ)^7)^n * (81*mu) = 3*(3^(7*n+3)*mu) by rw [← pow_mul]; ring), ← heq', iterate_one, s1, s2, hw, s3]
  -- the `-5` rider with the second rise
  have hL : T^[3*k + J + 3] (2^(3*k) * 3^(7*n+3-2*k) * mu - 7) = w := by
    have hc : 1 ≤ 3^(7*n+3-2*k)*mu := Nat.mul_pos (by positivity) hmu1
    have laps := lap_iter (p := 3) (q := 8) (s := 9) (d := 7) (by norm_num) (by norm_num)
      rule_a k (3^(7*n+3-2*k)*mu) hc
    have e5 : (9:ℕ)^k * (3^(7*n+3-2*k)*mu) = 3^(7*n+3)*mu := by
      rw [(show (9:ℕ)^k = 3^(2*k) by rw [pow_mul]; norm_num), ← mul_assoc, ← pow_add,
        show 2*k + (7*n+3-2*k) = 7*n+3 by omega]
    have s1 : T (3^(7*n+3)*mu - 7) = 2^J*t' - 1 := by
      unfold T; split_ifs <;> omega
    have s2 : T^[J] (2^J*t' - 1) = 3^J*t' - 1 := by
      rw [T_eq]; exact TriplingSecondOddRunCutoff.shortcut_oddRun J t' ht'
    have hz : (4*w) % 12 = 8 := by omega
    have hb := rule_b (4*w) hz
    rw [show (4*w - 2)/3 = 3^J*t' - 1 by omega, show 4*w/4 = w by omega] at hb
    rw [show 3*k + J + 3 = 2 + (J + (1 + 3*k)) by ring, iterate_add_apply, iterate_add_apply,
      iterate_add_apply, (show (2:ℕ)^(3*k) * 3^(7*n+3-2*k) * mu = 8^k * (3^(7*n+3-2*k)*mu) by
        rw [pow_mul]; ring), laps, e5, iterate_one, s1, s2, hb]
  exact ⟨hL.trans hR.symm, hR⟩

/-- (e) **Size.** With `B + 5 = 3·2^(11n+3)·μ`, `k = (7n+3)/2` and `n ≥ 11`,
`Q = 2^(3k)·3^(7n+3-2k)·μ - 7` satisfies `38 Q < B`. -/
theorem size {n mu B : ℕ} (hn : 11 ≤ n) (hmu : 1 ≤ mu) (hB : B + 5 = 3*2^(11*n+3)*mu) :
    38*(2^(3*((7*n+3)/2)) * 3^(7*n+3-2*((7*n+3)/2)) * mu - 7) < B := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 6 := ⟨m - 6, by omega⟩
    have hk : (7*((i+6)+(i+6))+3)/2 = 7*i+43 := by omega
    have he : 7*((i+6)+(i+6))+3 - 2*(7*i+43) = 1 := by omega
    rw [hk, he, pow_one, show 3*(7*i+43) = 21*i+129 by ring,
      show (2:ℕ)^(21*i+129)*3*mu = 3*(2^(21*i+129)*mu) by ring]
    have hP : 0 < 2^(21*i+129)*mu := Nat.mul_pos (by positivity) hmu
    have hY : 64 ≤ 2^(i+6) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 6 ≤ i+6 by omega))
    have hB2 : B + 5 = 3*2^(i+6)*(2^(21*i+129)*mu) := by
      rw [hB, show 11*((i+6)+(i+6))+3 = (i+6) + (21*i+129) by ring, pow_add]
      ring
    have hmain : 192*(2^(21*i+129)*mu) ≤ 3*2^(i+6)*(2^(21*i+129)*mu) :=
      Nat.mul_le_mul (show 192 ≤ 3*2^(i+6) by omega) le_rfl
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, m = i + 5 := ⟨m - 5, by omega⟩
    have hk : (7*(2*(i+5)+1)+3)/2 = 7*i+40 := by omega
    have he : 7*(2*(i+5)+1)+3 - 2*(7*i+40) = 0 := by omega
    rw [hk, he, pow_zero, mul_one, show 3*(7*i+40) = 21*i+120 by ring]
    have hP : 0 < 2^(21*i+120)*mu := Nat.mul_pos (by positivity) hmu
    have hY : 16 ≤ 2^(i+4) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ i+4 by omega))
    have hB2 : B + 5 = 3*2^(i+4)*(2^(21*i+120)*mu) := by
      rw [hB, show 11*(2*(i+5)+1)+3 = (i+4) + (21*i+120) by ring, pow_add]
      ring
    have hmain : 48*(2^(21*i+120)*mu) ≤ 3*2^(i+4)*(2^(21*i+120)*mu) :=
      Nat.mul_le_mul (show 48 ≤ 3*2^(i+4) by omega) le_rfl
    omega

#print axioms rule_a
#print axioms rule_b
#print axioms rule_c
#print axioms merge
#print axioms size
end TriplingRiderMerge
end CollatzConjecture
