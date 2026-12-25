set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1718.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1718, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1718 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1718.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1718

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1718: u = 0 + 1718*2 = 3436, B = 1979218, arrivals 67/129. -/
theorem cell0_arrivals :
    iter 67 1979218 = 1 ∧ iter 129 17812961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1979218 ↔ P 17812961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 1979218 = iter 128 17812961 := by
  decide +kernel
/-- Cell 1 at j = 1718: u = 1 + 1718*4 = 6873, B = 3958930, arrivals 84/114. -/
theorem cell1_arrivals :
    iter 84 3958930 = 1 ∧ iter 114 35630369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3958930 ↔ P 35630369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3958930 = iter 113 35630369 := by
  decide +kernel
/-- Cell 2 at j = 1718: u = 7 + 1718*8 = 13751, B = 7920658, arrivals 66/112. -/
theorem cell2_arrivals :
    iter 66 7920658 = 1 ∧ iter 112 71285921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7920658 ↔ P 71285921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 7920658 = iter 111 71285921 := by
  decide +kernel
/-- Cell 3 at j = 1718: u = 11 + 1718*16 = 27499, B = 15839506, arrivals 124/208. -/
theorem cell3_arrivals :
    iter 124 15839506 = 1 ∧ iter 208 142555553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15839506 ↔ P 142555553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 207, value 2. -/
theorem cell3_meet : iter 207 15839506 = iter 207 142555553 := by
  decide +kernel
/-- Cell 4 at j = 1718: u = 19 + 1718*32 = 54995, B = 31677202, arrivals 87/125. -/
theorem cell4_arrivals :
    iter 87 31677202 = 1 ∧ iter 125 285094817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31677202 ↔ P 285094817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 31677202 = iter 124 285094817 := by
  decide +kernel
/-- Cell 5 at j = 1718: u = 3 + 1718*64 = 109955, B = 63334162, arrivals 145/88. -/
theorem cell5_arrivals :
    iter 145 63334162 = 1 ∧ iter 88 570007457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63334162 ↔ P 570007457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 63334162 ≠ iter k 570007457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1718: u = 99 + 1718*128 = 220003, B = 126721810, arrivals 165/89. -/
theorem cell6_arrivals :
    iter 165 126721810 = 1 ∧ iter 89 1140496289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126721810 ↔ P 1140496289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 126721810 = iter 164 1140496289 := by
  decide +kernel
/-- Cell 7 at j = 1718: u = 35 + 1718*256 = 439843, B = 253349650, arrivals 120/128. -/
theorem cell7_arrivals :
    iter 120 253349650 = 1 ∧ iter 128 2280146849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253349650 ↔ P 2280146849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 127, value 2. -/
theorem cell7_meet : iter 127 253349650 = iter 127 2280146849 := by
  decide +kernel
/-- Cell 8 at j = 1718: u = 419 + 1718*512 = 880035, B = 506900242, arrivals 194/91. -/
theorem cell8_arrivals :
    iter 194 506900242 = 1 ∧ iter 91 4562102177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506900242 ↔ P 4562102177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 506900242 ≠ iter k 4562102177 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1718: u = 675 + 1718*1024 = 1759907, B = 1013706514, arrivals 214/138. -/
theorem cell9_arrivals :
    iter 214 1013706514 = 1 ∧ iter 138 9123358625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013706514 ↔ P 9123358625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 1013706514 = iter 213 9123358625 := by
  decide +kernel
/-- Cell 10 at j = 1718: u = 163 + 1718*2048 = 3518627, B = 2026729234, arrivals 150/207. -/
theorem cell10_arrivals :
    iter 150 2026729234 = 1 ∧ iter 207 18240563105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2026729234 ↔ P 18240563105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2026729234 ≠ iter k 18240563105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1718: u = 1187 + 1718*4096 = 7038115, B = 4053954322, arrivals 132/124. -/
theorem cell11_arrivals :
    iter 132 4053954322 = 1 ∧ iter 124 36485588897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4053954322 ↔ P 36485588897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 4053954322 = iter 131 36485588897 := by
  decide +kernel
/-- Cell 12 at j = 1718: u = 7331 + 1718*8192 = 14081187, B = 8110763794, arrivals 301/122. -/
theorem cell12_arrivals :
    iter 301 8110763794 = 1 ∧ iter 122 72996874145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8110763794 ↔ P 72996874145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8110763794 ≠ iter k 72996874145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1718: u = 3235 + 1718*16384 = 28150947, B = 16214945554, arrivals 80/218. -/
theorem cell13_arrivals :
    iter 80 16214945554 = 1 ∧ iter 218 145934509985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16214945554 ↔ P 145934509985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 16214945554 = iter 217 145934509985 := by
  decide +kernel
/-- Cell 14 at j = 1718: u = 11427 + 1718*32768 = 56306851, B = 32432746258, arrivals 127/284. -/
theorem cell14_arrivals :
    iter 127 32432746258 = 1 ∧ iter 284 291894716321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32432746258 ↔ P 291894716321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32432746258 ≠ iter k 291894716321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1718: u = 27811 + 1718*131072 = 225209507, B = 129720676114, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 129720676114 = 1 ∧ iter 183 1167486085025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129720676114 ↔ P 1167486085025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 144459767. -/
theorem cell16_meet : iter 32 129720676114 = iter 32 1167486085025 := by
  decide +kernel
/-- Cell 17 at j = 1718: u = 224419 + 1718*262144 = 450587811, B = 259538579218, arrivals 203/176. -/
theorem cell17_arrivals :
    iter 203 259538579218 = 1 ∧ iter 176 2335847212961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259538579218 ↔ P 2335847212961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 259538579218 ≠ iter k 2335847212961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1718: u = 93347 + 1718*524288 = 900820131, B = 518872395538, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 518872395538 = 1 ∧ iter 147 4669851559841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518872395538 ↔ P 4669851559841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 68560598. -/
theorem cell18_meet : iter 43 518872395538 = iter 43 4669851559841 := by
  decide +kernel
/-- Cell 28 at j = 1718: u = 409824419 + 1718*452984832 = 778637765795, B = 448495353098002, arrivals 228/228. -/
theorem cell28_arrivals :
    iter 228 448495353098002 = 1 ∧ iter 228 4036458177882017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448495353098002 ↔ P 4036458177882017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 177, value 551729. -/
theorem cell28_meet : iter 177 448495353098002 = iter 177 4036458177882017 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1718: [5, 8, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 63334162 ≠ iter k 570007457 ∧
    iter k 506900242 ≠ iter k 4562102177 ∧
    iter k 2026729234 ≠ iter k 18240563105 ∧
    iter k 8110763794 ≠ iter k 72996874145 ∧
    iter k 32432746258 ≠ iter k 291894716321 ∧
    iter k 259538579218 ≠ iter k 2335847212961 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1718
