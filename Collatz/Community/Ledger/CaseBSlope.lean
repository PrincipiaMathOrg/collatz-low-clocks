import Mathlib.Tactic
import Collatz.Community.Ledger.SparseBlockKraftCount
import Collatz.Community.Ledger.CaseBTrajectory

/-!
# Slope (profitability) lemma for the tiny-ancestor class `3 + j`

Part `lean-d5c783065bd9`. For a tiny ancestor `z` of
`X = shortcutStep^[3+j] (9 * blockB M r i - 1)` with `196609 * z ≤ B`
and odd count `o ≤ M + 6 + j`, the profitability predicate
`P_j m o := (81 * 196609 - 1) * 3^j * 2^m ≤ 8 * 2^j * 3^o` holds.
This is the `slope_run` input to `CaseBAssignedGen.exists_assigned_gen`.
-/

namespace CollatzConjecture.CaseBSlope

set_option maxHeartbeats 1000000

open CollatzConjecture.SparseBlockKraftCount
  (affine_bound even_bound blockB blockB_pos)

/-- Power key: `81K * 2^(M+6+j) ≤ 3^(j+1) * 2^(4M+101-j)` for
`j ≤ 4M + 100`, where `K = 196609`. -/
theorem pow_key {M j : ℕ} (hj : j ≤ 4 * M + 100) :
    81 * 196609 * 2 ^ (M + 6 + j) ≤ 3 ^ (j + 1) * 2 ^ (4 * M + 101 - j) := by
  have hK : 81 * 196609 ≤ 2 ^ 24 := by norm_num
  have h1 : 81 * 196609 * 2 ^ (M + 6 + j) ≤ 2 ^ (M + 30 + j) := by
    calc 81 * 196609 * 2 ^ (M + 6 + j)
        ≤ 2 ^ 24 * 2 ^ (M + 6 + j) := Nat.mul_le_mul_right _ hK
      _ = 2 ^ (M + 30 + j) := by rw [← pow_add]; congr 1; omega
  refine h1.trans ?_
  -- Multiply through by `3 ^ (4M + 100 - j)` and cancel.
  set t := 4 * M + 100 - j with ht
  have hjt : j + t = 4 * M + 100 := by omega
  have hmul : 3 ^ t * 2 ^ (M + 30 + j)
      ≤ 3 ^ t * (3 ^ (j + 1) * 2 ^ (4 * M + 101 - j)) := by
    calc 3 ^ t * 2 ^ (M + 30 + j)
        ≤ 4 ^ t * 2 ^ (M + 30 + j) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) t)
      _ = 2 ^ (9 * M + 230 - j) := by
          rw [show (4 : ℕ) ^ t = 2 ^ (2 * t) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
            ← pow_add]
          congr 1
          omega
      _ = 2 ^ (5 * M + 129) * 2 ^ (4 * M + 101 - j) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ (4 * M + 101) * 2 ^ (4 * M + 101 - j) := by
          apply Nat.mul_le_mul_right
          calc (2 : ℕ) ^ (5 * M + 129) = 32 ^ M * 2 ^ 129 := by
                rw [pow_add, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
            _ ≤ 81 ^ M * 3 ^ 101 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) M)
                  (by norm_num)
            _ = 3 ^ (4 * M + 101) := by
                rw [pow_add, show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul]
      _ = 3 ^ t * (3 ^ (j + 1) * 2 ^ (4 * M + 101 - j)) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by norm_num) t)

/-- Slope/profitability for the class `3 + j`. -/
theorem slope_run {M r A0 j i z m : ℕ}
    (hj : j ≤ 4 * M + 100)
    (hr : 17 + 243 * r = 2 ^ (4 * M + 100) * A0)
    (hA0 : 1 ≤ A0) (hz : 0 < z)
    (hpay : 196609 * z ≤ blockB M r i)
    (hpath : shortcutStep^[m] z
      = shortcutStep^[3 + j] (9 * blockB M r i - 1))
    (hodd : shortcutOddCount m z ≤ M + 6 + j) :
    (81 * 196609 - 1) * 3 ^ j * 2 ^ m
      ≤ 8 * 2 ^ j * 3 ^ (shortcutOddCount m z) := by
  set L := 4 * M + 100 with hL
  set B := blockB M r i with hB
  set A := A0 + 243 * i with hA
  set X := shortcutStep^[3 + j] (9 * B - 1) with hX
  set o := shortcutOddCount m z with ho
  set a := 2 ^ (m - o) with ha
  have hApos : 0 < A := by omega
  have hBpos : 0 < B := blockB_pos M r i
  have hk : 17 + 243 * (r + 2 ^ L * i) = 2 ^ L * A := by
    rw [hA]
    have hr' : 17 + 243 * r = 2 ^ L * A0 := hr
    have hexp : 243 * (2 ^ L * i) = 2 ^ L * (243 * i) := by ring
    have hexp2 : 2 ^ L * (A0 + 243 * i) = 2 ^ L * A0 + 2 ^ L * (243 * i) := by
      ring
    omega
  have hBeq : B = 10 + 144 * (r + 2 ^ L * i) := rfl
  -- `X + 1 = 3^(j+1) * 2^(L+1-j) * A`
  have hX1 : X + 1 = 3 ^ (j + 1) * 2 ^ (L + 1 - j) * A := by
    have h := CollatzConjecture.CaseBTrajectory.step_three_add_add_one
      (k := r + 2 ^ L * i) (L := L) (w := A) (r := j) hApos hk (by omega)
    rw [hX, hBeq]
    exact h
  -- `27 * B + 2 = 2^(L+4) * A`
  have h27 : 27 * B + 2 = 2 ^ (L + 4) * A := by
    have hpow : (2 : ℕ) ^ (L + 4) = 16 * 2 ^ L := by
      rw [pow_add]; norm_num; ring
    rw [hpow, hBeq]
    have hexp : (16 * 2 ^ L) * A = 16 * (2 ^ L * A) := by ring
    omega
  -- affine and even bounds
  have haffine : 2 ^ m * (X + 1) ≤ 3 ^ o * (z + a) := by
    have h := affine_bound m z
    rw [hpath] at h
    exact h
  have heven : a * X ≤ 2 ^ o * z := by
    have h := even_bound m z hz
    rw [hpath] at h
    exact h
  -- `81K * 2^o ≤ X + 1`
  have h81 : 81 * 196609 * 2 ^ o ≤ X + 1 := by
    rw [hX1]
    calc 81 * 196609 * 2 ^ o
        ≤ 81 * 196609 * 2 ^ (M + 6 + j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hodd)
      _ ≤ 3 ^ (j + 1) * 2 ^ (4 * M + 101 - j) := pow_key hj
      _ ≤ 3 ^ (j + 1) * 2 ^ (L + 1 - j) * A := by
          have hA1 : 1 ≤ A := hApos
          have he : 4 * M + 101 - j = L + 1 - j := by omega
          rw [he]
          exact Nat.le_mul_of_pos_right _ hApos
  -- key: `(81K - 1) * (z + a) ≤ 81 * B + 6`
  have hkey : (81 * 196609 - 1) * (z + a) ≤ 81 * B + 6 := by
    by_contra hcon
    push Not at hcon
    have h81z : 81 * (196609 * z) ≤ 81 * B := Nat.mul_le_mul_left 81 hpay
    have ha1 : (81 * 196609 - 1) * a ≥ z + 7 := by omega
    have hXge : B ≤ X := by
      have h8 : 81 * B + 6 ≤ 8 * (X + 1) := by
        rw [hX1]
        have h3j : 3 * 2 ^ j ≤ 3 ^ (j + 1) := by
          rw [pow_succ]
          have h23 := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) j
          calc 3 * 2 ^ j ≤ 3 * 3 ^ j := Nat.mul_le_mul_left 3 h23
            _ = 3 ^ j * 3 := by ring
        calc 81 * B + 6 = 3 * (27 * B + 2) := by ring
          _ = 3 * (2 ^ (L + 4) * A) := by rw [h27]
          _ ≤ 8 * (3 ^ (j + 1) * 2 ^ (L + 1 - j) * A) := by
              have hpow : (2 : ℕ) ^ (L + 4)
                  = 2 ^ j * 2 ^ (L + 1 - j) * 8 := by
                rw [show L + 4 = j + (L + 1 - j) + 3 by omega,
                  pow_add, pow_add]
                norm_num
              rw [hpow]
              calc 3 * (2 ^ j * 2 ^ (L + 1 - j) * 8 * A)
                  = (3 * 2 ^ j) * (8 * 2 ^ (L + 1 - j) * A) := by ring
                _ ≤ 3 ^ (j + 1) * (8 * 2 ^ (L + 1 - j) * A) :=
                    Nat.mul_le_mul_right _ h3j
                _ = 8 * (3 ^ (j + 1) * 2 ^ (L + 1 - j) * A) := by ring
      omega
    -- `(z + 7 + a) * X ≤ 81K * a * X ≤ (X + 1) * z`, so `7X + aX ≤ z`
    have hmul : (z + 7 + a) * X ≤ (X + 1) * z := by
      calc (z + 7 + a) * X ≤ 81 * 196609 * a * X := by
            apply Nat.mul_le_mul_right
            omega
        _ = 81 * 196609 * (a * X) := by ring
        _ ≤ 81 * 196609 * (2 ^ o * z) := Nat.mul_le_mul_left _ heven
        _ = (81 * 196609 * 2 ^ o) * z := by ring
        _ ≤ (X + 1) * z := Nat.mul_le_mul_right z h81
    have hz7 : 7 * X ≤ z := by
      have hexp : (z + 7 + a) * X = z * X + 7 * X + a * X := by ring
      have hexp2 : (X + 1) * z = X * z + z := by ring
      have hcomm : z * X = X * z := by ring
      omega
    omega
  -- combine
  have hcomb : (81 * 196609 - 1) * 3 ^ j * (z + a)
      ≤ 8 * 2 ^ j * (X + 1) := by
    have hRHS : 8 * 2 ^ j * (X + 1) = 3 ^ j * (81 * B + 6) := by
      rw [hX1]
      have hpow : (2 : ℕ) ^ (L + 1 - j) * 2 ^ j = 2 ^ (L + 1) := by
        rw [← pow_add]; congr 1; omega
      calc 8 * 2 ^ j * (3 ^ (j + 1) * 2 ^ (L + 1 - j) * A)
          = 3 ^ j * (24 * (2 ^ (L + 1 - j) * 2 ^ j) * A) := by
            rw [pow_succ]; ring
        _ = 3 ^ j * (24 * 2 ^ (L + 1) * A) := by rw [hpow]
        _ = 3 ^ j * (3 * (2 ^ (L + 4) * A)) := by
            have hpow2 : (2 : ℕ) ^ (L + 4) = 8 * 2 ^ (L + 1) := by
              rw [show L + 4 = (L + 1) + 3 by omega, pow_add]
              norm_num
              ring
            rw [hpow2]
            ring
        _ = 3 ^ j * (81 * B + 6) := by
            rw [← h27]
            ring
    rw [hRHS]
    calc (81 * 196609 - 1) * 3 ^ j * (z + a)
        = 3 ^ j * ((81 * 196609 - 1) * (z + a)) := by ring
      _ ≤ 3 ^ j * (81 * B + 6) := Nat.mul_le_mul_left _ hkey
  have hfinal : ((81 * 196609 - 1) * 3 ^ j * 2 ^ m) * (z + a)
      ≤ (8 * 2 ^ j * 3 ^ o) * (z + a) := by
    calc ((81 * 196609 - 1) * 3 ^ j * 2 ^ m) * (z + a)
        = ((81 * 196609 - 1) * 3 ^ j * (z + a)) * 2 ^ m := by ring
      _ ≤ (8 * 2 ^ j * (X + 1)) * 2 ^ m :=
          Nat.mul_le_mul_right _ hcomb
      _ = 8 * 2 ^ j * (2 ^ m * (X + 1)) := by ring
      _ ≤ 8 * 2 ^ j * (3 ^ o * (z + a)) :=
          Nat.mul_le_mul_left _ haffine
      _ = (8 * 2 ^ j * 3 ^ o) * (z + a) := by ring
  exact Nat.le_of_mul_le_mul_right hfinal (by positivity)

#print axioms pow_key
#print axioms slope_run

end CollatzConjecture.CaseBSlope
