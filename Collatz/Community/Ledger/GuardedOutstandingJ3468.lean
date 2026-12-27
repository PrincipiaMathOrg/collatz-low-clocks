set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3468.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3468, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3468 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3468.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3468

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










/-- Cell 0 at j = 3468: u = 0 + 3468*2 = 6936, B = 3995218, arrivals 57/122. -/
theorem cell0_arrivals :
    iter 57 3995218 = 1 ∧ iter 122 35956961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3995218 ↔ P 35956961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3995218 ≠ iter k 35956961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3468: u = 1 + 3468*4 = 13873, B = 7990930, arrivals 164/169. -/
theorem cell1_arrivals :
    iter 164 7990930 = 1 ∧ iter 169 71918369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7990930 ↔ P 71918369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7990930 ≠ iter k 71918369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3468: u = 7 + 3468*8 = 27751, B = 15984658, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 15984658 = 1 ∧ iter 132 143861921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15984658 ↔ P 143861921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 1739. -/
theorem cell2_meet : iter 94 15984658 = iter 94 143861921 := by
  decide +kernel
/-- Cell 3 at j = 3468: u = 11 + 3468*16 = 55499, B = 31967506, arrivals 144/171. -/
theorem cell3_arrivals :
    iter 144 31967506 = 1 ∧ iter 171 287707553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31967506 ↔ P 287707553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31967506 ≠ iter k 287707553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3468: u = 19 + 3468*32 = 110995, B = 63933202, arrivals 61/99. -/
theorem cell4_arrivals :
    iter 61 63933202 = 1 ∧ iter 99 575398817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63933202 ↔ P 575398817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 63933202 = iter 98 575398817 := by
  decide +kernel
/-- Cell 5 at j = 3468: u = 3 + 3468*64 = 221955, B = 127846162, arrivals 84/116. -/
theorem cell5_arrivals :
    iter 84 127846162 = 1 ∧ iter 116 1150615457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127846162 ↔ P 1150615457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 127846162 = iter 115 1150615457 := by
  decide +kernel
/-- Cell 6 at j = 3468: u = 99 + 3468*128 = 444003, B = 255745810, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 255745810 = 1 ∧ iter 117 2301712289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255745810 ↔ P 2301712289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 14401946. -/
theorem cell6_meet : iter 20 255745810 = iter 20 2301712289 := by
  decide +kernel
/-- Cell 7 at j = 3468: u = 35 + 3468*256 = 887843, B = 511397650, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 511397650 = 1 ∧ iter 86 4602578849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511397650 ↔ P 4602578849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51197510. -/
theorem cell7_meet : iter 16 511397650 = iter 16 4602578849 := by
  decide +kernel
/-- Cell 8 at j = 3468: u = 419 + 3468*512 = 1776035, B = 1022996242, arrivals 168/119. -/
theorem cell8_arrivals :
    iter 168 1022996242 = 1 ∧ iter 119 9206966177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022996242 ↔ P 9206966177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1022996242 ≠ iter k 9206966177 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3468: u = 675 + 3468*1024 = 3551907, B = 2045898514, arrivals 66/104. -/
theorem cell9_arrivals :
    iter 66 2045898514 = 1 ∧ iter 104 18413086625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2045898514 ↔ P 18413086625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 2045898514 = iter 103 18413086625 := by
  decide +kernel
/-- Cell 10 at j = 3468: u = 163 + 3468*2048 = 7102627, B = 4091113234, arrivals 89/132. -/
theorem cell10_arrivals :
    iter 89 4091113234 = 1 ∧ iter 132 36820019105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4091113234 ↔ P 36820019105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4091113234 ≠ iter k 36820019105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3468: u = 1187 + 3468*4096 = 14206115, B = 8182722322, arrivals 198/114. -/
theorem cell11_arrivals :
    iter 198 8182722322 = 1 ∧ iter 114 73644500897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8182722322 ↔ P 73644500897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 8182722322 = iter 197 73644500897 := by
  decide +kernel
/-- Cell 12 at j = 3468: u = 7331 + 3468*8192 = 28417187, B = 16368299794, arrivals 226/107. -/
theorem cell12_arrivals :
    iter 226 16368299794 = 1 ∧ iter 107 147314698145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16368299794 ↔ P 147314698145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16368299794 ≠ iter k 147314698145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3468: u = 3235 + 3468*16384 = 56822947, B = 32730017554, arrivals 176/135. -/
theorem cell13_arrivals :
    iter 176 32730017554 = 1 ∧ iter 135 294570157985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32730017554 ↔ P 294570157985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32730017554 ≠ iter k 294570157985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3468: u = 11427 + 3468*32768 = 113650851, B = 65462890258, arrivals 209/231. -/
theorem cell14_arrivals :
    iter 209 65462890258 = 1 ∧ iter 231 589166012321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65462890258 ↔ P 589166012321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 65462890258 = iter 230 589166012321 := by
  decide +kernel
/-- Cell 16 at j = 3468: u = 27811 + 3468*131072 = 454585507, B = 261841252114, arrivals 168/233. -/
theorem cell16_arrivals :
    iter 168 261841252114 = 1 ∧ iter 233 2356571269025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261841252114 ↔ P 2356571269025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261841252114 ≠ iter k 2356571269025 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3468: u = 224419 + 3468*262144 = 909339811, B = 523779731218, arrivals 139/131. -/
theorem cell17_arrivals :
    iter 139 523779731218 = 1 ∧ iter 131 4714017580961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523779731218 ↔ P 4714017580961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 523779731218 = iter 138 4714017580961 := by
  decide +kernel
/-- Cell 18 at j = 3468: u = 93347 + 3468*524288 = 1818324131, B = 1047354699538, arrivals 308/270. -/
theorem cell18_arrivals :
    iter 308 1047354699538 = 1 ∧ iter 270 9426192295841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047354699538 ↔ P 9426192295841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 307, value 2. -/
theorem cell18_meet : iter 307 1047354699538 = iter 307 9426192295841 := by
  decide +kernel
/-- Cell 28 at j = 3468: u = 409824419 + 3468*452984832 = 1571361221795, B = 905104063754002, arrivals 256/202. -/
theorem cell28_arrivals :
    iter 256 905104063754002 = 1 ∧ iter 202 8145936573786017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905104063754002 ↔ P 8145936573786017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 905104063754002 = iter 255 8145936573786017 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3468: [0, 1, 3, 8, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3995218 ≠ iter k 35956961 ∧
    iter k 7990930 ≠ iter k 71918369 ∧
    iter k 31967506 ≠ iter k 287707553 ∧
    iter k 1022996242 ≠ iter k 9206966177 ∧
    iter k 4091113234 ≠ iter k 36820019105 ∧
    iter k 16368299794 ≠ iter k 147314698145 ∧
    iter k 32730017554 ≠ iter k 294570157985 ∧
    iter k 261841252114 ≠ iter k 2356571269025 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3468
