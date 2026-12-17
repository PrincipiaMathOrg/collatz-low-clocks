import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- B-side wallet rows from n-5c67da93ff (jackrichardson), formalized uniformly
   in the class parameter t.  T is the shortcut Collatz step.  The defective
   u=239 row is excluded.  Wallet/gamma/Below semantics are not claimed;
   these are the integrality and contact identities only.  No callback
   is discharged. -/
namespace Row314BSideWalletRows

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => T (iter n x)

theorem iter_succ (n x : Nat) : iter (n + 1) x = T (iter n x) := rfl

theorem row_u162 (t : Nat) :
    ∃ C, 177147 * C + 1720100 = 131072 * 2 ^ (770 + 4374 * (162 + 243 * t)) ∧ iter 17 (9 * C - 1) = 2 ^ (770 + 4374 * (162 + 243 * t)) - 12 ∧ iter 25 C = 1 + 2 ^ (770 + 4374 * (162 + 243 * t)) / 256 := by
  have hNmod : 2 ^ (770 + 4374 * (162 + 243 * t)) % 177147 = 94063 := by
    have e : 770 + 4374 * (162 + 243 * t) = 709358 + 1062882 * t := by ring
    rw [e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
      show 2 ^ 709358 % 177147 = 94063 from by decide +kernel,
      Nat.pow_mod,
      show 2 ^ 1062882 % 177147 = 1 from by decide +kernel]
    simp
  obtain ⟨C, hC⟩ : ∃ C, 177147 * C + 1720100 = 131072 * 2 ^ (770 + 4374 * (162 + 243 * t)) :=
    ⟨(131072 * 2 ^ (770 + 4374 * (162 + 243 * t)) - 1720100) / 177147, by omega⟩
  have hNdiv : 2 ^ (770 + 4374 * (162 + 243 * t)) = 67108864 * 2 ^ (744 + 4374 * (162 + 243 * t)) := by
    rw [show (67108864 : Nat) = 2 ^ 26 from rfl, ← Nat.pow_add]
    congr 1; ring
  have hNmod26 : 2 ^ (770 + 4374 * (162 + 243 * t)) % 67108864 = 0 := by rw [hNdiv]; exact Nat.mul_mod_right _ _
  have hNge : 12 ≤ 2 ^ (770 + 4374 * (162 + 243 * t)) := by
    have hpos : 0 < 2 ^ (744 + 4374 * (162 + 243 * t)) := pow_pos (by norm_num) _
    rw [hNdiv]; clear hC hNmod; omega
  have hCmod : C % 67108864 = 63377364 := by
    have h1 : (177147 * C + 1720100) % 67108864 = 0 := by
      rw [hC, hNdiv]
      exact Nat.mod_eq_zero_of_dvd ⟨131072 * 2 ^ (744 + 4374 * (162 + 243 * t)), by ring⟩
    have h2 : (4480819 * (177147 * C + 1720100)) % 67108864 = 0 := by
      rw [Nat.mul_mod, h1]
    have h3 : (C + 4480819 * 1720100) % 67108864 = 0 := by
      have e : 4480819 * (177147 * C + 1720100)
          = (C + 4480819 * 1720100) + 67108864 * (11828 * C) := by ring
      rw [e, Nat.add_mod, Nat.mul_mod] at h2
      simp at h2
      clear hC hNdiv hNmod hNmod26 hNge h1
      omega
    clear hC hNdiv hNmod hNmod26 hNge h1 h2
    omega
  have hN256 : 2 ^ (770 + 4374 * (162 + 243 * t)) = 256 * 2 ^ (762 + 4374 * (162 + 243 * t)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; ring
  have hdiv256 : 256 * (2 ^ (770 + 4374 * (162 + 243 * t)) / 256) = 2 ^ (770 + 4374 * (162 + 243 * t)) := by
    rw [hN256, Nat.mul_div_cancel_left _ (by norm_num)]
  have hu0 : 1 * iter 0 (9 * C - 1) + 1 = 9 * C := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256; omega
  have hu1 : 2 * iter 1 (9 * C - 1) + 2 = 27 * C := by
    have hp : iter 0 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256; omega
    have hstep : 2 * T (iter 0 (9 * C - 1)) = 3 * iter 0 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 3 * hu0
  have hu2 : 4 * iter 2 (9 * C - 1) + 4 = 81 * C := by
    have hp : iter 1 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0; omega
    have hstep : 2 * T (iter 1 (9 * C - 1)) = 3 * iter 1 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 3 * hu1
  have hu3 : 8 * iter 3 (9 * C - 1) + 4 = 81 * C := by
    have hp : iter 2 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1; omega
    have hstep : 2 * T (iter 2 (9 * C - 1)) = iter 2 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 1 * hu2
  have hu4 : 16 * iter 4 (9 * C - 1) + 4 = 81 * C := by
    have hp : iter 3 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2; omega
    have hstep : 2 * T (iter 3 (9 * C - 1)) = iter 3 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 1 * hu3
  have hu5 : 32 * iter 5 (9 * C - 1) = 243 * C + 4 := by
    have hp : iter 4 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3; omega
    have hstep : 2 * T (iter 4 (9 * C - 1)) = 3 * iter 4 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 3 * hu4
  have hu6 : 64 * iter 6 (9 * C - 1) = 243 * C + 4 := by
    have hp : iter 5 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4; omega
    have hstep : 2 * T (iter 5 (9 * C - 1)) = iter 5 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 1 * hu5
  have hu7 : 128 * iter 7 (9 * C - 1) = 729 * C + 76 := by
    have hp : iter 6 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5; omega
    have hstep : 2 * T (iter 6 (9 * C - 1)) = 3 * iter 6 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 3 * hu6
  have hu8 : 256 * iter 8 (9 * C - 1) = 729 * C + 76 := by
    have hp : iter 7 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    have hstep : 2 * T (iter 7 (9 * C - 1)) = iter 7 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 1 * hu7
  have hu9 : 512 * iter 9 (9 * C - 1) = 2187 * C + 484 := by
    have hp : iter 8 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    have hstep : 2 * T (iter 8 (9 * C - 1)) = 3 * iter 8 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 3 * hu8
  have hu10 : 1024 * iter 10 (9 * C - 1) = 6561 * C + 1964 := by
    have hp : iter 9 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    have hstep : 2 * T (iter 9 (9 * C - 1)) = 3 * iter 9 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 3 * hu9
  have hu11 : 2048 * iter 11 (9 * C - 1) = 6561 * C + 1964 := by
    have hp : iter 10 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    have hstep : 2 * T (iter 10 (9 * C - 1)) = iter 10 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 1 * hu10
  have hu12 : 4096 * iter 12 (9 * C - 1) = 6561 * C + 1964 := by
    have hp : iter 11 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    have hstep : 2 * T (iter 11 (9 * C - 1)) = iter 11 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 1 * hu11
  have hu13 : 8192 * iter 13 (9 * C - 1) = 19683 * C + 9988 := by
    have hp : iter 12 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega
    have hstep : 2 * T (iter 12 (9 * C - 1)) = 3 * iter 12 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
    rw [iter_succ]
    linear_combination 4096 * hstep + 3 * hu12
  have hu14 : 16384 * iter 14 (9 * C - 1) = 59049 * C + 38156 := by
    have hp : iter 13 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
    have hstep : 2 * T (iter 13 (9 * C - 1)) = 3 * iter 13 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13; omega
    rw [iter_succ]
    linear_combination 8192 * hstep + 3 * hu13
  have hu15 : 32768 * iter 15 (9 * C - 1) = 59049 * C + 38156 := by
    have hp : iter 14 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13; omega
    have hstep : 2 * T (iter 14 (9 * C - 1)) = iter 14 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14; omega
    rw [iter_succ]
    linear_combination 16384 * hstep + 1 * hu14
  have hu16 : 65536 * iter 16 (9 * C - 1) = 177147 * C + 147236 := by
    have hp : iter 15 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14; omega
    have hstep : 2 * T (iter 15 (9 * C - 1)) = 3 * iter 15 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15; omega
    rw [iter_succ]
    linear_combination 32768 * hstep + 3 * hu15
  have hu17 : 131072 * iter 17 (9 * C - 1) = 177147 * C + 147236 := by
    have hp : iter 16 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15; omega
    have hstep : 2 * T (iter 16 (9 * C - 1)) = iter 16 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16; omega
    rw [iter_succ]
    linear_combination 65536 * hstep + 1 * hu16
  have hl0 : 1 * iter 0 C = 1 * C + 0 := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17; omega
  have hl1 : 2 * iter 1 C = 1 * C + 0 := by
    have hp : iter 0 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17; omega
    have hstep : 2 * T (iter 0 C) = iter 0 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 1 * hl0
  have hl2 : 4 * iter 2 C = 1 * C + 0 := by
    have hp : iter 1 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0; omega
    have hstep : 2 * T (iter 1 C) = iter 1 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 1 * hl1
  have hl3 : 8 * iter 3 C = 3 * C + 4 := by
    have hp : iter 2 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1; omega
    have hstep : 2 * T (iter 2 C) = 3 * iter 2 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 3 * hl2
  have hl4 : 16 * iter 4 C = 3 * C + 4 := by
    have hp : iter 3 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2; omega
    have hstep : 2 * T (iter 3 C) = iter 3 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 1 * hl3
  have hl5 : 32 * iter 5 C = 3 * C + 4 := by
    have hp : iter 4 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3; omega
    have hstep : 2 * T (iter 4 C) = iter 4 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 1 * hl4
  have hl6 : 64 * iter 6 C = 3 * C + 4 := by
    have hp : iter 5 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4; omega
    have hstep : 2 * T (iter 5 C) = iter 5 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 1 * hl5
  have hl7 : 128 * iter 7 C = 3 * C + 4 := by
    have hp : iter 6 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5; omega
    have hstep : 2 * T (iter 6 C) = iter 6 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 1 * hl6
  have hl8 : 256 * iter 8 C = 9 * C + 140 := by
    have hp : iter 7 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega
    have hstep : 2 * T (iter 7 C) = 3 * iter 7 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 3 * hl7
  have hl9 : 512 * iter 9 C = 27 * C + 676 := by
    have hp : iter 8 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega
    have hstep : 2 * T (iter 8 C) = 3 * iter 8 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 3 * hl8
  have hl10 : 1024 * iter 10 C = 81 * C + 2540 := by
    have hp : iter 9 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega
    have hstep : 2 * T (iter 9 C) = 3 * iter 9 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 3 * hl9
  have hl11 : 2048 * iter 11 C = 243 * C + 8644 := by
    have hp : iter 10 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega
    have hstep : 2 * T (iter 10 C) = 3 * iter 10 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 3 * hl10
  have hl12 : 4096 * iter 12 C = 729 * C + 27980 := by
    have hp : iter 11 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega
    have hstep : 2 * T (iter 11 C) = 3 * iter 11 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 3 * hl11
  have hl13 : 8192 * iter 13 C = 729 * C + 27980 := by
    have hp : iter 12 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega
    have hstep : 2 * T (iter 12 C) = iter 12 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega
    rw [iter_succ]
    linear_combination 4096 * hstep + 1 * hl12
  have hl14 : 16384 * iter 14 C = 729 * C + 27980 := by
    have hp : iter 13 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega
    have hstep : 2 * T (iter 13 C) = iter 13 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13; omega
    rw [iter_succ]
    linear_combination 8192 * hstep + 1 * hl13
  have hl15 : 32768 * iter 15 C = 729 * C + 27980 := by
    have hp : iter 14 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13; omega
    have hstep : 2 * T (iter 14 C) = iter 14 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14; omega
    rw [iter_succ]
    linear_combination 16384 * hstep + 1 * hl14
  have hl16 : 65536 * iter 16 C = 2187 * C + 116708 := by
    have hp : iter 15 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14; omega
    have hstep : 2 * T (iter 15 C) = 3 * iter 15 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15; omega
    rw [iter_succ]
    linear_combination 32768 * hstep + 3 * hl15
  have hl17 : 131072 * iter 17 C = 2187 * C + 116708 := by
    have hp : iter 16 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15; omega
    have hstep : 2 * T (iter 16 C) = iter 16 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16; omega
    rw [iter_succ]
    linear_combination 65536 * hstep + 1 * hl16
  have hl18 : 262144 * iter 18 C = 6561 * C + 481196 := by
    have hp : iter 17 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16; omega
    have hstep : 2 * T (iter 17 C) = 3 * iter 17 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17; omega
    rw [iter_succ]
    linear_combination 131072 * hstep + 3 * hl17
  have hl19 : 524288 * iter 19 C = 19683 * C + 1705732 := by
    have hp : iter 18 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17; omega
    have hstep : 2 * T (iter 18 C) = 3 * iter 18 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18; omega
    rw [iter_succ]
    linear_combination 262144 * hstep + 3 * hl18
  have hl20 : 1048576 * iter 20 C = 19683 * C + 1705732 := by
    have hp : iter 19 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18; omega
    have hstep : 2 * T (iter 19 C) = iter 19 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19; omega
    rw [iter_succ]
    linear_combination 524288 * hstep + 1 * hl19
  have hl21 : 2097152 * iter 21 C = 59049 * C + 6165772 := by
    have hp : iter 20 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19; omega
    have hstep : 2 * T (iter 20 C) = 3 * iter 20 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20; omega
    rw [iter_succ]
    linear_combination 1048576 * hstep + 3 * hl20
  have hl22 : 4194304 * iter 22 C = 59049 * C + 6165772 := by
    have hp : iter 21 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20; omega
    have hstep : 2 * T (iter 21 C) = iter 21 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21; omega
    rw [iter_succ]
    linear_combination 2097152 * hstep + 1 * hl21
  have hl23 : 8388608 * iter 23 C = 59049 * C + 6165772 := by
    have hp : iter 22 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21; omega
    have hstep : 2 * T (iter 22 C) = iter 22 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22; omega
    rw [iter_succ]
    linear_combination 4194304 * hstep + 1 * hl22
  have hl24 : 16777216 * iter 24 C = 59049 * C + 6165772 := by
    have hp : iter 23 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22; omega
    have hstep : 2 * T (iter 23 C) = iter 23 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22 hl23; omega
    rw [iter_succ]
    linear_combination 8388608 * hstep + 1 * hl23
  have hl25 : 33554432 * iter 25 C = 177147 * C + 35274532 := by
    have hp : iter 24 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22 hl23; omega
    have hstep : 2 * T (iter 24 C) = 3 * iter 24 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22 hl23; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22 hl23 hl24; omega
    rw [iter_succ]
    linear_combination 16777216 * hstep + 3 * hl24
  refine ⟨C, hC, ?_, ?_⟩
  · have key : 131072 * (iter 17 (9 * C - 1) + 12) = 131072 * 2 ^ (770 + 4374 * (162 + 243 * t)) := by
      linear_combination hu17 + 1 * hC
    have := Nat.mul_left_cancel (by norm_num : 0 < 131072) key
    clear hC hNdiv hNmod hNmod26 hN256 hdiv256 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hl18 hl19 hl20 hl21 hl22 hl23 hl24 hl25 hCmod key; omega
  · have key : 33554432 * iter 25 C = 33554432 * (1 + 2 ^ (770 + 4374 * (162 + 243 * t)) / 256) := by
      linear_combination hl25 + 1 * hC - 131072 * hdiv256
    exact Nat.mul_left_cancel (by norm_num : 0 < 33554432) key
#print axioms row_u162

theorem row_u71 (t : Nat) :
    ∃ C, 177147 * C + 1510148 = 131072 * 2 ^ (770 + 4374 * (71 + 243 * t)) ∧ iter 20 (9 * C - 1) = iter 3 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) := by
  have hNmod : 2 ^ (770 + 4374 * (71 + 243 * t)) % 177147 = 28453 := by
    have e : 770 + 4374 * (71 + 243 * t) = 311324 + 1062882 * t := by ring
    rw [e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
      show 2 ^ 311324 % 177147 = 28453 from by decide +kernel,
      Nat.pow_mod,
      show 2 ^ 1062882 % 177147 = 1 from by decide +kernel]
    simp
  obtain ⟨C, hC⟩ : ∃ C, 177147 * C + 1510148 = 131072 * 2 ^ (770 + 4374 * (71 + 243 * t)) :=
    ⟨(131072 * 2 ^ (770 + 4374 * (71 + 243 * t)) - 1510148) / 177147, by omega⟩
  have hNdiv : 2 ^ (770 + 4374 * (71 + 243 * t)) = 67108864 * 2 ^ (744 + 4374 * (71 + 243 * t)) := by
    rw [show (67108864 : Nat) = 2 ^ 26 from rfl, ← Nat.pow_add]
    congr 1; ring
  have hNmod26 : 2 ^ (770 + 4374 * (71 + 243 * t)) % 67108864 = 0 := by rw [hNdiv]; exact Nat.mul_mod_right _ _
  have hNge : 12 ≤ 2 ^ (770 + 4374 * (71 + 243 * t)) := by
    have hpos : 0 < 2 ^ (744 + 4374 * (71 + 243 * t)) := pow_pos (by norm_num) _
    rw [hNdiv]; clear hC hNmod; omega
  have hCmod : C % 67108864 = 21123636 := by
    have h1 : (177147 * C + 1510148) % 67108864 = 0 := by
      rw [hC, hNdiv]
      exact Nat.mod_eq_zero_of_dvd ⟨131072 * 2 ^ (744 + 4374 * (71 + 243 * t)), by ring⟩
    have h2 : (4480819 * (177147 * C + 1510148)) % 67108864 = 0 := by
      rw [Nat.mul_mod, h1]
    have h3 : (C + 4480819 * 1510148) % 67108864 = 0 := by
      have e : 4480819 * (177147 * C + 1510148)
          = (C + 4480819 * 1510148) + 67108864 * (11828 * C) := by ring
      rw [e, Nat.add_mod, Nat.mul_mod] at h2
      simp at h2
      clear hC hNdiv hNmod hNmod26 hNge h1
      omega
    clear hC hNdiv hNmod hNmod26 hNge h1 h2
    omega
  have hb0 : 1 * iter 0 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) + 12 = 1 * 2 ^ (770 + 4374 * (71 + 243 * t)) := by
    unfold iter; clear hC hNdiv hNmod hCmod; omega
  have hb1 : 2 * iter 1 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) + 12 = 1 * 2 ^ (770 + 4374 * (71 + 243 * t)) := by
    have hp : iter 0 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) % 2 = 0 := by clear hC hNdiv hNmod hCmod; omega
    have hstep : 2 * T (iter 0 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12)) = iter 0 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hCmod hb0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 1 * hb0
  have hb2 : 4 * iter 2 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) + 12 = 1 * 2 ^ (770 + 4374 * (71 + 243 * t)) := by
    have hp : iter 1 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) % 2 = 0 := by clear hC hNdiv hNmod hCmod hb0; omega
    have hstep : 2 * T (iter 1 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12)) = iter 1 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hCmod hb0 hb1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 1 * hb1
  have hb3 : 8 * iter 3 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) + 32 = 3 * 2 ^ (770 + 4374 * (71 + 243 * t)) := by
    have hp : iter 2 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) % 2 = 1 := by clear hC hNdiv hNmod hCmod hb0 hb1; omega
    have hstep : 2 * T (iter 2 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12)) = 3 * iter 2 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hCmod hb0 hb1; omega)]; clear hC hNdiv hNmod hCmod hb0 hb1 hb2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 3 * hb2
  have hu0 : 1 * iter 0 (9 * C - 1) + 1 = 9 * C := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3; omega
  have hu1 : 2 * iter 1 (9 * C - 1) + 2 = 27 * C := by
    have hp : iter 0 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3; omega
    have hstep : 2 * T (iter 0 (9 * C - 1)) = 3 * iter 0 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 3 * hu0
  have hu2 : 4 * iter 2 (9 * C - 1) + 4 = 81 * C := by
    have hp : iter 1 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0; omega
    have hstep : 2 * T (iter 1 (9 * C - 1)) = 3 * iter 1 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 3 * hu1
  have hu3 : 8 * iter 3 (9 * C - 1) + 4 = 81 * C := by
    have hp : iter 2 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1; omega
    have hstep : 2 * T (iter 2 (9 * C - 1)) = iter 2 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 1 * hu2
  have hu4 : 16 * iter 4 (9 * C - 1) + 4 = 81 * C := by
    have hp : iter 3 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2; omega
    have hstep : 2 * T (iter 3 (9 * C - 1)) = iter 3 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 1 * hu3
  have hu5 : 32 * iter 5 (9 * C - 1) = 243 * C + 4 := by
    have hp : iter 4 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3; omega
    have hstep : 2 * T (iter 4 (9 * C - 1)) = 3 * iter 4 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 3 * hu4
  have hu6 : 64 * iter 6 (9 * C - 1) = 729 * C + 44 := by
    have hp : iter 5 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4; omega
    have hstep : 2 * T (iter 5 (9 * C - 1)) = 3 * iter 5 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 3 * hu5
  have hu7 : 128 * iter 7 (9 * C - 1) = 2187 * C + 196 := by
    have hp : iter 6 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5; omega
    have hstep : 2 * T (iter 6 (9 * C - 1)) = 3 * iter 6 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 3 * hu6
  have hu8 : 256 * iter 8 (9 * C - 1) = 2187 * C + 196 := by
    have hp : iter 7 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    have hstep : 2 * T (iter 7 (9 * C - 1)) = iter 7 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 1 * hu7
  have hu9 : 512 * iter 9 (9 * C - 1) = 6561 * C + 844 := by
    have hp : iter 8 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    have hstep : 2 * T (iter 8 (9 * C - 1)) = 3 * iter 8 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 3 * hu8
  have hu10 : 1024 * iter 10 (9 * C - 1) = 19683 * C + 3044 := by
    have hp : iter 9 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    have hstep : 2 * T (iter 9 (9 * C - 1)) = 3 * iter 9 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 3 * hu9
  have hu11 : 2048 * iter 11 (9 * C - 1) = 19683 * C + 3044 := by
    have hp : iter 10 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    have hstep : 2 * T (iter 10 (9 * C - 1)) = iter 10 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 1 * hu10
  have hu12 : 4096 * iter 12 (9 * C - 1) = 19683 * C + 3044 := by
    have hp : iter 11 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    have hstep : 2 * T (iter 11 (9 * C - 1)) = iter 11 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 1 * hu11
  have hu13 : 8192 * iter 13 (9 * C - 1) = 19683 * C + 3044 := by
    have hp : iter 12 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega
    have hstep : 2 * T (iter 12 (9 * C - 1)) = iter 12 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
    rw [iter_succ]
    linear_combination 4096 * hstep + 1 * hu12
  have hu14 : 16384 * iter 14 (9 * C - 1) = 59049 * C + 17324 := by
    have hp : iter 13 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
    have hstep : 2 * T (iter 13 (9 * C - 1)) = 3 * iter 13 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13; omega
    rw [iter_succ]
    linear_combination 8192 * hstep + 3 * hu13
  have hu15 : 32768 * iter 15 (9 * C - 1) = 177147 * C + 68356 := by
    have hp : iter 14 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13; omega
    have hstep : 2 * T (iter 14 (9 * C - 1)) = 3 * iter 14 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14; omega
    rw [iter_succ]
    linear_combination 16384 * hstep + 3 * hu14
  have hu16 : 65536 * iter 16 (9 * C - 1) = 177147 * C + 68356 := by
    have hp : iter 15 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14; omega
    have hstep : 2 * T (iter 15 (9 * C - 1)) = iter 15 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15; omega
    rw [iter_succ]
    linear_combination 32768 * hstep + 1 * hu15
  have hu17 : 131072 * iter 17 (9 * C - 1) = 177147 * C + 68356 := by
    have hp : iter 16 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15; omega
    have hstep : 2 * T (iter 16 (9 * C - 1)) = iter 16 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16; omega
    rw [iter_succ]
    linear_combination 65536 * hstep + 1 * hu16
  have hu18 : 262144 * iter 18 (9 * C - 1) = 531441 * C + 336140 := by
    have hp : iter 17 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16; omega
    have hstep : 2 * T (iter 17 (9 * C - 1)) = 3 * iter 17 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16; omega)]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17; omega
    rw [iter_succ]
    linear_combination 131072 * hstep + 3 * hu17
  have hu19 : 524288 * iter 19 (9 * C - 1) = 531441 * C + 336140 := by
    have hp : iter 18 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17; omega
    have hstep : 2 * T (iter 18 (9 * C - 1)) = iter 18 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hu18; omega
    rw [iter_succ]
    linear_combination 262144 * hstep + 1 * hu18
  have hu20 : 1048576 * iter 20 (9 * C - 1) = 531441 * C + 336140 := by
    have hp : iter 19 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hu18; omega
    have hstep : 2 * T (iter 19 (9 * C - 1)) = iter 19 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hb0 hb1 hb2 hb3 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hu17 hu18 hu19; omega
    rw [iter_succ]
    linear_combination 524288 * hstep + 1 * hu19
  refine ⟨C, hC, ?_⟩
  · have key : 1048576 * iter 20 (9 * C - 1) = 1048576 * iter 3 (2 ^ (770 + 4374 * (71 + 243 * t)) - 12) := by
      linear_combination hu20 + 3 * hC - 131072 * hb3 - 2097152
    exact Nat.mul_left_cancel (by norm_num : 0 < 1048576) key
#print axioms row_u71

theorem row_u2mod9 (t : Nat) :
    ∃ C, 6561 * C + 52933 = 4096 * 2 ^ (770 + 4374 * (2 + 9 * t)) ∧ iter 12 (9 * C - 1) = 2 ^ (770 + 4374 * (2 + 9 * t)) - 12 ∧ iter 15 C = 2 ^ (770 + 4374 * (2 + 9 * t)) / 8 - 1 := by
  have hNmod : 2 ^ (770 + 4374 * (2 + 9 * t)) % 6561 = 2209 := by
    have e : 770 + 4374 * (2 + 9 * t) = 9518 + 39366 * t := by ring
    rw [e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
      show 2 ^ 9518 % 6561 = 2209 from by decide +kernel,
      Nat.pow_mod,
      show 2 ^ 39366 % 6561 = 1 from by decide +kernel]
    simp
  obtain ⟨C, hC⟩ : ∃ C, 6561 * C + 52933 = 4096 * 2 ^ (770 + 4374 * (2 + 9 * t)) :=
    ⟨(4096 * 2 ^ (770 + 4374 * (2 + 9 * t)) - 52933) / 6561, by omega⟩
  have hNdiv : 2 ^ (770 + 4374 * (2 + 9 * t)) = 67108864 * 2 ^ (744 + 4374 * (2 + 9 * t)) := by
    rw [show (67108864 : Nat) = 2 ^ 26 from rfl, ← Nat.pow_add]
    congr 1; ring
  have hNmod26 : 2 ^ (770 + 4374 * (2 + 9 * t)) % 67108864 = 0 := by rw [hNdiv]; exact Nat.mul_mod_right _ _
  have hNge : 12 ≤ 2 ^ (770 + 4374 * (2 + 9 * t)) := by
    have hpos : 0 < 2 ^ (744 + 4374 * (2 + 9 * t)) := pow_pos (by norm_num) _
    rw [hNdiv]; clear hC hNmod; omega
  have hCmod : C % 67108864 = 51377499 := by
    have h1 : (6561 * C + 52933) % 67108864 = 0 := by
      rw [hC, hNdiv]
      exact Nat.mod_eq_zero_of_dvd ⟨4096 * 2 ^ (744 + 4374 * (2 + 9 * t)), by ring⟩
    have h2 : (53873249 * (6561 * C + 52933)) % 67108864 = 0 := by
      rw [Nat.mul_mod, h1]
    have h3 : (C + 53873249 * 52933) % 67108864 = 0 := by
      have e : 53873249 * (6561 * C + 52933)
          = (C + 53873249 * 52933) + 67108864 * (5267 * C) := by ring
      rw [e, Nat.add_mod, Nat.mul_mod] at h2
      simp at h2
      clear hC hNdiv hNmod hNmod26 hNge h1
      omega
    clear hC hNdiv hNmod hNmod26 hNge h1 h2
    omega
  have hN8 : 2 ^ (770 + 4374 * (2 + 9 * t)) = 8 * 2 ^ (767 + 4374 * (2 + 9 * t)) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; ring
  have hdiv8 : 8 * (2 ^ (770 + 4374 * (2 + 9 * t)) / 8) = 2 ^ (770 + 4374 * (2 + 9 * t)) := by
    rw [hN8, Nat.mul_div_cancel_left _ (by norm_num)]
  have hu0 : 1 * iter 0 (9 * C - 1) + 1 = 9 * C := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8; omega
  have hu1 : 2 * iter 1 (9 * C - 1) + 1 = 9 * C := by
    have hp : iter 0 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8; omega
    have hstep : 2 * T (iter 0 (9 * C - 1)) = iter 0 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 1 * hu0
  have hu2 : 4 * iter 2 (9 * C - 1) + 1 = 27 * C := by
    have hp : iter 1 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0; omega
    have hstep : 2 * T (iter 1 (9 * C - 1)) = 3 * iter 1 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 3 * hu1
  have hu3 : 8 * iter 3 (9 * C - 1) + 1 = 27 * C := by
    have hp : iter 2 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1; omega
    have hstep : 2 * T (iter 2 (9 * C - 1)) = iter 2 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 1 * hu2
  have hu4 : 16 * iter 4 (9 * C - 1) = 81 * C + 5 := by
    have hp : iter 3 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2; omega
    have hstep : 2 * T (iter 3 (9 * C - 1)) = 3 * iter 3 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 3 * hu3
  have hu5 : 32 * iter 5 (9 * C - 1) = 243 * C + 31 := by
    have hp : iter 4 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3; omega
    have hstep : 2 * T (iter 4 (9 * C - 1)) = 3 * iter 4 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 3 * hu4
  have hu6 : 64 * iter 6 (9 * C - 1) = 243 * C + 31 := by
    have hp : iter 5 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4; omega
    have hstep : 2 * T (iter 5 (9 * C - 1)) = iter 5 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 1 * hu5
  have hu7 : 128 * iter 7 (9 * C - 1) = 243 * C + 31 := by
    have hp : iter 6 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5; omega
    have hstep : 2 * T (iter 6 (9 * C - 1)) = iter 6 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 1 * hu6
  have hu8 : 256 * iter 8 (9 * C - 1) = 729 * C + 221 := by
    have hp : iter 7 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    have hstep : 2 * T (iter 7 (9 * C - 1)) = 3 * iter 7 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 3 * hu7
  have hu9 : 512 * iter 9 (9 * C - 1) = 2187 * C + 919 := by
    have hp : iter 8 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    have hstep : 2 * T (iter 8 (9 * C - 1)) = 3 * iter 8 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 3 * hu8
  have hu10 : 1024 * iter 10 (9 * C - 1) = 2187 * C + 919 := by
    have hp : iter 9 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    have hstep : 2 * T (iter 9 (9 * C - 1)) = iter 9 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 1 * hu9
  have hu11 : 2048 * iter 11 (9 * C - 1) = 6561 * C + 3781 := by
    have hp : iter 10 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    have hstep : 2 * T (iter 10 (9 * C - 1)) = 3 * iter 10 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 3 * hu10
  have hu12 : 4096 * iter 12 (9 * C - 1) = 6561 * C + 3781 := by
    have hp : iter 11 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    have hstep : 2 * T (iter 11 (9 * C - 1)) = iter 11 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 1 * hu11
  have hl0 : 1 * iter 0 C = 1 * C + 0 := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
  have hl1 : 2 * iter 1 C = 3 * C + 1 := by
    have hp : iter 0 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
    have hstep : 2 * T (iter 0 C) = 3 * iter 0 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 3 * hl0
  have hl2 : 4 * iter 2 C = 9 * C + 5 := by
    have hp : iter 1 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0; omega
    have hstep : 2 * T (iter 1 C) = 3 * iter 1 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 3 * hl1
  have hl3 : 8 * iter 3 C = 9 * C + 5 := by
    have hp : iter 2 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1; omega
    have hstep : 2 * T (iter 2 C) = iter 2 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 1 * hl2
  have hl4 : 16 * iter 4 C = 27 * C + 23 := by
    have hp : iter 3 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2; omega
    have hstep : 2 * T (iter 3 C) = 3 * iter 3 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 3 * hl3
  have hl5 : 32 * iter 5 C = 81 * C + 85 := by
    have hp : iter 4 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3; omega
    have hstep : 2 * T (iter 4 C) = 3 * iter 4 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 3 * hl4
  have hl6 : 64 * iter 6 C = 243 * C + 287 := by
    have hp : iter 5 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4; omega
    have hstep : 2 * T (iter 5 C) = 3 * iter 5 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 3 * hl5
  have hl7 : 128 * iter 7 C = 243 * C + 287 := by
    have hp : iter 6 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5; omega
    have hstep : 2 * T (iter 6 C) = iter 6 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 1 * hl6
  have hl8 : 256 * iter 8 C = 729 * C + 989 := by
    have hp : iter 7 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega
    have hstep : 2 * T (iter 7 C) = 3 * iter 7 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 3 * hl7
  have hl9 : 512 * iter 9 C = 729 * C + 989 := by
    have hp : iter 8 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega
    have hstep : 2 * T (iter 8 C) = iter 8 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 1 * hl8
  have hl10 : 1024 * iter 10 C = 729 * C + 989 := by
    have hp : iter 9 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega
    have hstep : 2 * T (iter 9 C) = iter 9 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 1 * hl9
  have hl11 : 2048 * iter 11 C = 2187 * C + 3991 := by
    have hp : iter 10 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega
    have hstep : 2 * T (iter 10 C) = 3 * iter 10 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 3 * hl10
  have hl12 : 4096 * iter 12 C = 2187 * C + 3991 := by
    have hp : iter 11 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega
    have hstep : 2 * T (iter 11 C) = iter 11 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 1 * hl11
  have hl13 : 8192 * iter 13 C = 2187 * C + 3991 := by
    have hp : iter 12 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega
    have hstep : 2 * T (iter 12 C) = iter 12 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega
    rw [iter_succ]
    linear_combination 4096 * hstep + 1 * hl12
  have hl14 : 16384 * iter 14 C = 6561 * C + 20165 := by
    have hp : iter 13 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega
    have hstep : 2 * T (iter 13 C) = 3 * iter 13 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13; omega
    rw [iter_succ]
    linear_combination 8192 * hstep + 3 * hl13
  have hl15 : 32768 * iter 15 C = 6561 * C + 20165 := by
    have hp : iter 14 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13; omega
    have hstep : 2 * T (iter 14 C) = iter 14 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14; omega
    rw [iter_succ]
    linear_combination 16384 * hstep + 1 * hl14
  refine ⟨C, hC, ?_, ?_⟩
  · have key : 4096 * (iter 12 (9 * C - 1) + 12) = 4096 * 2 ^ (770 + 4374 * (2 + 9 * t)) := by
      linear_combination hu12 + 1 * hC
    have := Nat.mul_left_cancel (by norm_num : 0 < 4096) key
    clear hC hNdiv hNmod hNmod26 hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hCmod key; omega
  · have key : 32768 * (iter 15 C + 1) = 32768 * (2 ^ (770 + 4374 * (2 + 9 * t)) / 8) := by
      linear_combination hl15 + 1 * hC - 4096 * hdiv8
    have := Nat.mul_left_cancel (by norm_num : 0 < 32768) key
    clear hC hNdiv hNmod hNmod26 hN8 hdiv8 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hCmod key; omega
#print axioms row_u2mod9

theorem row_u3mod9 (t : Nat) :
    ∃ C, 6561 * C + 9077 = 512 * 2 ^ (770 + 4374 * (3 + 9 * t)) ∧ iter 12 (9 * C - 1) = 2 ^ (770 + 4374 * (3 + 9 * t)) / 8 - 1 ∧ iter 17 C = 1 + 9 * 2 ^ (770 + 4374 * (3 + 9 * t)) / 256 := by
  have hNmod : 2 ^ (770 + 4374 * (3 + 9 * t)) % 6561 = 2209 := by
    have e : 770 + 4374 * (3 + 9 * t) = 13892 + 39366 * t := by ring
    rw [e, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
      show 2 ^ 13892 % 6561 = 2209 from by decide +kernel,
      Nat.pow_mod,
      show 2 ^ 39366 % 6561 = 1 from by decide +kernel]
    simp
  obtain ⟨C, hC⟩ : ∃ C, 6561 * C + 9077 = 512 * 2 ^ (770 + 4374 * (3 + 9 * t)) :=
    ⟨(512 * 2 ^ (770 + 4374 * (3 + 9 * t)) - 9077) / 6561, by omega⟩
  have hNdiv : 2 ^ (770 + 4374 * (3 + 9 * t)) = 67108864 * 2 ^ (744 + 4374 * (3 + 9 * t)) := by
    rw [show (67108864 : Nat) = 2 ^ 26 from rfl, ← Nat.pow_add]
    congr 1; ring
  have hNmod26 : 2 ^ (770 + 4374 * (3 + 9 * t)) % 67108864 = 0 := by rw [hNdiv]; exact Nat.mul_mod_right _ _
  have hNge : 12 ≤ 2 ^ (770 + 4374 * (3 + 9 * t)) := by
    have hpos : 0 < 2 ^ (744 + 4374 * (3 + 9 * t)) := pow_pos (by norm_num) _
    rw [hNdiv]; clear hC hNmod; omega
  have hCmod : C % 67108864 = 14810795 := by
    have h1 : (6561 * C + 9077) % 67108864 = 0 := by
      rw [hC, hNdiv]
      exact Nat.mod_eq_zero_of_dvd ⟨512 * 2 ^ (744 + 4374 * (3 + 9 * t)), by ring⟩
    have h2 : (53873249 * (6561 * C + 9077)) % 67108864 = 0 := by
      rw [Nat.mul_mod, h1]
    have h3 : (C + 53873249 * 9077) % 67108864 = 0 := by
      have e : 53873249 * (6561 * C + 9077)
          = (C + 53873249 * 9077) + 67108864 * (5267 * C) := by ring
      rw [e, Nat.add_mod, Nat.mul_mod] at h2
      simp at h2
      clear hC hNdiv hNmod hNmod26 hNge h1
      omega
    clear hC hNdiv hNmod hNmod26 hNge h1 h2
    omega
  have hN8 : 2 ^ (770 + 4374 * (3 + 9 * t)) = 8 * 2 ^ (767 + 4374 * (3 + 9 * t)) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; ring
  have hdiv8 : 8 * (2 ^ (770 + 4374 * (3 + 9 * t)) / 8) = 2 ^ (770 + 4374 * (3 + 9 * t)) := by
    rw [hN8, Nat.mul_div_cancel_left _ (by norm_num)]
  have hN256 : 2 ^ (770 + 4374 * (3 + 9 * t)) = 256 * 2 ^ (762 + 4374 * (3 + 9 * t)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; ring
  have hdiv256 : 256 * (2 ^ (770 + 4374 * (3 + 9 * t)) / 256) = 2 ^ (770 + 4374 * (3 + 9 * t)) := by
    rw [hN256, Nat.mul_div_cancel_left _ (by norm_num)]
  have hdiv9 : 256 * (9 * 2 ^ (770 + 4374 * (3 + 9 * t)) / 256) = 9 * 2 ^ (770 + 4374 * (3 + 9 * t)) := by
    rw [hN256, show 9 * (256 * 2 ^ (762 + 4374 * (3 + 9 * t)))
        = 256 * (9 * 2 ^ (762 + 4374 * (3 + 9 * t))) from by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hu0 : 1 * iter 0 (9 * C - 1) + 1 = 9 * C := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9; omega
  have hu1 : 2 * iter 1 (9 * C - 1) + 1 = 9 * C := by
    have hp : iter 0 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9; omega
    have hstep : 2 * T (iter 0 (9 * C - 1)) = iter 0 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 1 * hu0
  have hu2 : 4 * iter 2 (9 * C - 1) + 1 = 27 * C := by
    have hp : iter 1 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0; omega
    have hstep : 2 * T (iter 1 (9 * C - 1)) = 3 * iter 1 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 3 * hu1
  have hu3 : 8 * iter 3 (9 * C - 1) + 1 = 27 * C := by
    have hp : iter 2 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1; omega
    have hstep : 2 * T (iter 2 (9 * C - 1)) = iter 2 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 1 * hu2
  have hu4 : 16 * iter 4 (9 * C - 1) = 81 * C + 5 := by
    have hp : iter 3 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2; omega
    have hstep : 2 * T (iter 3 (9 * C - 1)) = 3 * iter 3 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 3 * hu3
  have hu5 : 32 * iter 5 (9 * C - 1) = 81 * C + 5 := by
    have hp : iter 4 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3; omega
    have hstep : 2 * T (iter 4 (9 * C - 1)) = iter 4 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 1 * hu4
  have hu6 : 64 * iter 6 (9 * C - 1) = 243 * C + 47 := by
    have hp : iter 5 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4; omega
    have hstep : 2 * T (iter 5 (9 * C - 1)) = 3 * iter 5 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 3 * hu5
  have hu7 : 128 * iter 7 (9 * C - 1) = 243 * C + 47 := by
    have hp : iter 6 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5; omega
    have hstep : 2 * T (iter 6 (9 * C - 1)) = iter 6 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 1 * hu6
  have hu8 : 256 * iter 8 (9 * C - 1) = 729 * C + 269 := by
    have hp : iter 7 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega
    have hstep : 2 * T (iter 7 (9 * C - 1)) = 3 * iter 7 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 3 * hu7
  have hu9 : 512 * iter 9 (9 * C - 1) = 729 * C + 269 := by
    have hp : iter 8 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7; omega
    have hstep : 2 * T (iter 8 (9 * C - 1)) = iter 8 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 1 * hu8
  have hu10 : 1024 * iter 10 (9 * C - 1) = 2187 * C + 1319 := by
    have hp : iter 9 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega
    have hstep : 2 * T (iter 9 (9 * C - 1)) = 3 * iter 9 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 3 * hu9
  have hu11 : 2048 * iter 11 (9 * C - 1) = 6561 * C + 4981 := by
    have hp : iter 10 (9 * C - 1) % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega
    have hstep : 2 * T (iter 10 (9 * C - 1)) = 3 * iter 10 (9 * C - 1) + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 3 * hu10
  have hu12 : 4096 * iter 12 (9 * C - 1) = 6561 * C + 4981 := by
    have hp : iter 11 (9 * C - 1) % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10; omega
    have hstep : 2 * T (iter 11 (9 * C - 1)) = iter 11 (9 * C - 1) := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 1 * hu11
  have hl0 : 1 * iter 0 C = 1 * C + 0 := by
    unfold iter; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
  have hl1 : 2 * iter 1 C = 3 * C + 1 := by
    have hp : iter 0 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega
    have hstep : 2 * T (iter 0 C) = 3 * iter 0 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0; omega
    rw [iter_succ]
    linear_combination 1 * hstep + 3 * hl0
  have hl2 : 4 * iter 2 C = 9 * C + 5 := by
    have hp : iter 1 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0; omega
    have hstep : 2 * T (iter 1 C) = 3 * iter 1 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1; omega
    rw [iter_succ]
    linear_combination 2 * hstep + 3 * hl1
  have hl3 : 8 * iter 3 C = 9 * C + 5 := by
    have hp : iter 2 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1; omega
    have hstep : 2 * T (iter 2 C) = iter 2 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2; omega
    rw [iter_succ]
    linear_combination 4 * hstep + 1 * hl2
  have hl4 : 16 * iter 4 C = 27 * C + 23 := by
    have hp : iter 3 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2; omega
    have hstep : 2 * T (iter 3 C) = 3 * iter 3 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3; omega
    rw [iter_succ]
    linear_combination 8 * hstep + 3 * hl3
  have hl5 : 32 * iter 5 C = 27 * C + 23 := by
    have hp : iter 4 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3; omega
    have hstep : 2 * T (iter 4 C) = iter 4 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4; omega
    rw [iter_succ]
    linear_combination 16 * hstep + 1 * hl4
  have hl6 : 64 * iter 6 C = 81 * C + 101 := by
    have hp : iter 5 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4; omega
    have hstep : 2 * T (iter 5 C) = 3 * iter 5 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5; omega
    rw [iter_succ]
    linear_combination 32 * hstep + 3 * hl5
  have hl7 : 128 * iter 7 C = 81 * C + 101 := by
    have hp : iter 6 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5; omega
    have hstep : 2 * T (iter 6 C) = iter 6 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega
    rw [iter_succ]
    linear_combination 64 * hstep + 1 * hl6
  have hl8 : 256 * iter 8 C = 243 * C + 431 := by
    have hp : iter 7 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega
    have hstep : 2 * T (iter 7 C) = 3 * iter 7 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega
    rw [iter_succ]
    linear_combination 128 * hstep + 3 * hl7
  have hl9 : 512 * iter 9 C = 243 * C + 431 := by
    have hp : iter 8 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7; omega
    have hstep : 2 * T (iter 8 C) = iter 8 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega
    rw [iter_succ]
    linear_combination 256 * hstep + 1 * hl8
  have hl10 : 1024 * iter 10 C = 729 * C + 1805 := by
    have hp : iter 9 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega
    have hstep : 2 * T (iter 9 C) = 3 * iter 9 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega
    rw [iter_succ]
    linear_combination 512 * hstep + 3 * hl9
  have hl11 : 2048 * iter 11 C = 2187 * C + 6439 := by
    have hp : iter 10 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega
    have hstep : 2 * T (iter 10 C) = 3 * iter 10 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega
    rw [iter_succ]
    linear_combination 1024 * hstep + 3 * hl10
  have hl12 : 4096 * iter 12 C = 6561 * C + 21365 := by
    have hp : iter 11 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega
    have hstep : 2 * T (iter 11 C) = 3 * iter 11 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega
    rw [iter_succ]
    linear_combination 2048 * hstep + 3 * hl11
  have hl13 : 8192 * iter 13 C = 19683 * C + 68191 := by
    have hp : iter 12 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega
    have hstep : 2 * T (iter 12 C) = 3 * iter 12 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega
    rw [iter_succ]
    linear_combination 4096 * hstep + 3 * hl12
  have hl14 : 16384 * iter 14 C = 59049 * C + 212765 := by
    have hp : iter 13 C % 2 = 1 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega
    have hstep : 2 * T (iter 13 C) = 3 * iter 13 C + 1 := by
      unfold T; rw [if_neg (by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12; omega)]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13; omega
    rw [iter_succ]
    linear_combination 8192 * hstep + 3 * hl13
  have hl15 : 32768 * iter 15 C = 59049 * C + 212765 := by
    have hp : iter 14 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13; omega
    have hstep : 2 * T (iter 14 C) = iter 14 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14; omega
    rw [iter_succ]
    linear_combination 16384 * hstep + 1 * hl14
  have hl16 : 65536 * iter 16 C = 59049 * C + 212765 := by
    have hp : iter 15 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14; omega
    have hstep : 2 * T (iter 15 C) = iter 15 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15; omega
    rw [iter_succ]
    linear_combination 32768 * hstep + 1 * hl15
  have hl17 : 131072 * iter 17 C = 59049 * C + 212765 := by
    have hp : iter 16 C % 2 = 0 := by clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15; omega
    have hstep : 2 * T (iter 16 C) = iter 16 C := by
      unfold T; rw [if_pos hp]; clear hC hNdiv hNmod hNmod26 hNge hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16; omega
    rw [iter_succ]
    linear_combination 65536 * hstep + 1 * hl16
  refine ⟨C, hC, ?_, ?_⟩
  · have key : 4096 * (iter 12 (9 * C - 1) + 1) = 4096 * (2 ^ (770 + 4374 * (3 + 9 * t)) / 8) := by
      linear_combination hu12 + 1 * hC - 512 * hdiv8
    have := Nat.mul_left_cancel (by norm_num : 0 < 4096) key
    clear hC hNdiv hNmod hNmod26 hN8 hdiv8 hN256 hdiv256 hdiv9 hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10 hu11 hu12 hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14 hl15 hl16 hl17 hCmod key; omega
  · have key : 131072 * iter 17 C = 131072 * (1 + 9 * 2 ^ (770 + 4374 * (3 + 9 * t)) / 256) := by
      linear_combination hl17 + 9 * hC - 512 * hdiv9
    exact Nat.mul_left_cancel (by norm_num : 0 < 131072) key
#print axioms row_u3mod9

end Row314BSideWalletRows
