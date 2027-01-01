set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3636.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3636, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3636 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3636.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3636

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










/-- Cell 0 at j = 3636: u = 0 + 3636*2 = 7272, B = 4188754, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4188754 = 1 ∧ iter 92 37698785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4188754 ↔ P 37698785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 59, value 13466. -/
theorem cell0_meet : iter 59 4188754 = iter 59 37698785 := by
  decide +kernel
/-- Cell 1 at j = 3636: u = 1 + 3636*4 = 14545, B = 8378002, arrivals 112/93. -/
theorem cell1_arrivals :
    iter 112 8378002 = 1 ∧ iter 93 75402017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8378002 ↔ P 75402017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8378002 ≠ iter k 75402017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3636: u = 7 + 3636*8 = 29095, B = 16758802, arrivals 121/113. -/
theorem cell2_arrivals :
    iter 121 16758802 = 1 ∧ iter 113 150829217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16758802 ↔ P 150829217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 16758802 = iter 120 150829217 := by
  decide +kernel
/-- Cell 3 at j = 3636: u = 11 + 3636*16 = 58187, B = 33515794, arrivals 98/122. -/
theorem cell3_arrivals :
    iter 98 33515794 = 1 ∧ iter 122 301642145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33515794 ↔ P 301642145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 33515794 = iter 121 301642145 := by
  decide +kernel
/-- Cell 4 at j = 3636: u = 19 + 3636*32 = 116371, B = 67029778, arrivals 134/123. -/
theorem cell4_arrivals :
    iter 134 67029778 = 1 ∧ iter 123 603268001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67029778 ↔ P 603268001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67029778 ≠ iter k 603268001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3636: u = 3 + 3636*64 = 232707, B = 134039314, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 134039314 = 1 ∧ iter 124 1206353825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134039314 ↔ P 1206353825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 161576. -/
theorem cell5_meet : iter 62 134039314 = iter 62 1206353825 := by
  decide +kernel
/-- Cell 6 at j = 3636: u = 99 + 3636*128 = 465507, B = 268132114, arrivals 125/163. -/
theorem cell6_arrivals :
    iter 125 268132114 = 1 ∧ iter 163 2413189025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268132114 ↔ P 2413189025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 268132114 = iter 162 2413189025 := by
  decide +kernel
/-- Cell 7 at j = 3636: u = 35 + 3636*256 = 930851, B = 536170258, arrivals 64/64. -/
theorem cell7_arrivals :
    iter 64 536170258 = 1 ∧ iter 64 4825532321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536170258 ↔ P 4825532321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53677568. -/
theorem cell7_meet : iter 16 536170258 = iter 16 4825532321 := by
  decide +kernel
/-- Cell 8 at j = 3636: u = 419 + 3636*512 = 1862051, B = 1072541458, arrivals 176/249. -/
theorem cell8_arrivals :
    iter 176 1072541458 = 1 ∧ iter 249 9652873121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072541458 ↔ P 9652873121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1072541458 ≠ iter k 9652873121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3636: u = 675 + 3636*1024 = 3723939, B = 2144988946, arrivals 131/166. -/
theorem cell9_arrivals :
    iter 131 2144988946 = 1 ∧ iter 166 19304900513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2144988946 ↔ P 19304900513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2144988946 ≠ iter k 19304900513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3636: u = 163 + 3636*2048 = 7446691, B = 4289294098, arrivals 102/365. -/
theorem cell10_arrivals :
    iter 102 4289294098 = 1 ∧ iter 365 38603646881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4289294098 ↔ P 38603646881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4289294098 ≠ iter k 38603646881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3636: u = 1187 + 3636*4096 = 14894243, B = 8579084050, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 8579084050 = 1 ∧ iter 103 77211756449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8579084050 ↔ P 77211756449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 90584696. -/
theorem cell11_meet : iter 24 8579084050 = iter 24 77211756449 := by
  decide +kernel
/-- Cell 12 at j = 3636: u = 7331 + 3636*8192 = 29793443, B = 17161023250, arrivals 253/107. -/
theorem cell12_arrivals :
    iter 253 17161023250 = 1 ∧ iter 107 154449209249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17161023250 ↔ P 154449209249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 252, value 2. -/
theorem cell12_meet : iter 252 17161023250 = iter 252 154449209249 := by
  decide +kernel
/-- Cell 13 at j = 3636: u = 3235 + 3636*16384 = 59575459, B = 34315464466, arrivals 170/330. -/
theorem cell13_arrivals :
    iter 170 34315464466 = 1 ∧ iter 330 308839180193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34315464466 ↔ P 308839180193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 329, value 2. -/
theorem cell13_meet : iter 329 34315464466 = iter 329 308839180193 := by
  decide +kernel
/-- Cell 14 at j = 3636: u = 11427 + 3636*32768 = 119155875, B = 68633784082, arrivals 106/109. -/
theorem cell14_arrivals :
    iter 106 68633784082 = 1 ∧ iter 109 617704056737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68633784082 ↔ P 617704056737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68633784082 ≠ iter k 617704056737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3636: u = 27811 + 3636*131072 = 476605603, B = 274524827410, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 274524827410 = 1 ∧ iter 135 2470723446689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274524827410 ↔ P 2470723446689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 2585315. -/
theorem cell16_meet : iter 69 274524827410 = iter 69 2470723446689 := by
  decide +kernel
/-- Cell 17 at j = 3636: u = 224419 + 3636*262144 = 953380003, B = 549146881810, arrivals 128/258. -/
theorem cell17_arrivals :
    iter 128 549146881810 = 1 ∧ iter 258 4942321936289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549146881810 ↔ P 4942321936289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 549146881810 = iter 257 4942321936289 := by
  decide +kernel
/-- Cell 18 at j = 3636: u = 93347 + 3636*524288 = 1906404515, B = 1098089000722, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1098089000722 = 1 ∧ iter 175 9882801006497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098089000722 ↔ P 9882801006497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 6894107. -/
theorem cell18_meet : iter 68 1098089000722 = iter 68 9882801006497 := by
  decide +kernel
/-- Cell 28 at j = 3636: u = 409824419 + 3636*452984832 = 1647462673571, B = 948938499976978, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 948938499976978 = 1 ∧ iter 180 8540446499792801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948938499976978 ↔ P 8540446499792801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 1904313227627. -/
theorem cell28_meet : iter 47 948938499976978 = iter 47 8540446499792801 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3636: [1, 4, 8, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8378002 ≠ iter k 75402017 ∧
    iter k 67029778 ≠ iter k 603268001 ∧
    iter k 1072541458 ≠ iter k 9652873121 ∧
    iter k 2144988946 ≠ iter k 19304900513 ∧
    iter k 4289294098 ≠ iter k 38603646881 ∧
    iter k 68633784082 ≠ iter k 617704056737 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3636
