set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1757.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1757, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1757 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1757.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1757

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










/-- Cell 0 at j = 1757: u = 0 + 1757*2 = 3514, B = 2024146, arrivals 129/110. -/
theorem cell0_arrivals :
    iter 129 2024146 = 1 ∧ iter 110 18217313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2024146 ↔ P 18217313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2024146 ≠ iter k 18217313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1757: u = 1 + 1757*4 = 7029, B = 4048786, arrivals 92/168. -/
theorem cell1_arrivals :
    iter 92 4048786 = 1 ∧ iter 168 36439073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4048786 ↔ P 36439073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 4048786 = iter 167 36439073 := by
  decide +kernel
/-- Cell 2 at j = 1757: u = 7 + 1757*8 = 14063, B = 8100370, arrivals 123/145. -/
theorem cell2_arrivals :
    iter 123 8100370 = 1 ∧ iter 145 72903329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8100370 ↔ P 72903329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 8100370 = iter 144 72903329 := by
  decide +kernel
/-- Cell 3 at j = 1757: u = 11 + 1757*16 = 28123, B = 16198930, arrivals 94/105. -/
theorem cell3_arrivals :
    iter 94 16198930 = 1 ∧ iter 105 145790369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16198930 ↔ P 145790369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16198930 ≠ iter k 145790369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1757: u = 19 + 1757*32 = 56243, B = 32396050, arrivals 152/152. -/
theorem cell4_arrivals :
    iter 152 32396050 = 1 ∧ iter 152 291564449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32396050 ↔ P 291564449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 329123. -/
theorem cell4_meet : iter 51 32396050 = iter 51 291564449 := by
  decide +kernel
/-- Cell 5 at j = 1757: u = 3 + 1757*64 = 112451, B = 64771858, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 64771858 = 1 ∧ iter 107 582946721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64771858 ↔ P 582946721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 17588. -/
theorem cell5_meet : iter 80 64771858 = iter 80 582946721 := by
  decide +kernel
/-- Cell 6 at j = 1757: u = 99 + 1757*128 = 224995, B = 129597202, arrivals 149/149. -/
theorem cell6_arrivals :
    iter 149 129597202 = 1 ∧ iter 149 1166374817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129597202 ↔ P 1166374817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 70, value 49430. -/
theorem cell6_meet : iter 70 129597202 = iter 70 1166374817 := by
  decide +kernel
/-- Cell 7 at j = 1757: u = 35 + 1757*256 = 449827, B = 259100434, arrivals 166/66. -/
theorem cell7_arrivals :
    iter 166 259100434 = 1 ∧ iter 66 2331903905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259100434 ↔ P 2331903905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 165, value 2. -/
theorem cell7_meet : iter 165 259100434 = iter 165 2331903905 := by
  decide +kernel
/-- Cell 8 at j = 1757: u = 419 + 1757*512 = 900003, B = 518401810, arrivals 175/102. -/
theorem cell8_arrivals :
    iter 175 518401810 = 1 ∧ iter 102 4665616289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518401810 ↔ P 4665616289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 518401810 ≠ iter k 4665616289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1757: u = 675 + 1757*1024 = 1799843, B = 1036709650, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1036709650 = 1 ∧ iter 138 9330386849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036709650 ↔ P 9330386849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 6689. -/
theorem cell9_meet : iter 106 1036709650 = iter 106 9330386849 := by
  decide +kernel
/-- Cell 10 at j = 1757: u = 163 + 1757*2048 = 3598499, B = 2072735506, arrivals 74/307. -/
theorem cell10_arrivals :
    iter 74 2072735506 = 1 ∧ iter 307 18654619553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2072735506 ↔ P 18654619553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2072735506 ≠ iter k 18654619553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1757: u = 1187 + 1757*4096 = 7197859, B = 4145966866, arrivals 178/105. -/
theorem cell11_arrivals :
    iter 178 4145966866 = 1 ∧ iter 105 37313701793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4145966866 ↔ P 37313701793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4145966866 ≠ iter k 37313701793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1757: u = 7331 + 1757*8192 = 14400675, B = 8294788882, arrivals 179/141. -/
theorem cell12_arrivals :
    iter 179 8294788882 = 1 ∧ iter 141 74653099937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8294788882 ↔ P 74653099937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8294788882 = iter 178 74653099937 := by
  decide +kernel
/-- Cell 13 at j = 1757: u = 3235 + 1757*16384 = 28789923, B = 16582995730, arrivals 142/104. -/
theorem cell13_arrivals :
    iter 142 16582995730 = 1 ∧ iter 104 149246961569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16582995730 ↔ P 149246961569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 2. -/
theorem cell13_meet : iter 141 16582995730 = iter 141 149246961569 := by
  decide +kernel
/-- Cell 14 at j = 1757: u = 11427 + 1757*32768 = 57584803, B = 33168846610, arrivals 211/246. -/
theorem cell14_arrivals :
    iter 211 33168846610 = 1 ∧ iter 246 298519619489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33168846610 ↔ P 298519619489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33168846610 ≠ iter k 298519619489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1757: u = 27811 + 1757*131072 = 230321315, B = 132665077522, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 132665077522 = 1 ∧ iter 126 1193985697697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132665077522 ↔ P 1193985697697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 259991. -/
theorem cell16_meet : iter 57 132665077522 = iter 57 1193985697697 := by
  decide +kernel
/-- Cell 17 at j = 1757: u = 224419 + 1757*262144 = 460811427, B = 265427382034, arrivals 138/146. -/
theorem cell17_arrivals :
    iter 138 265427382034 = 1 ∧ iter 146 2388846438305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265427382034 ↔ P 2388846438305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 265427382034 = iter 145 2388846438305 := by
  decide +kernel
/-- Cell 18 at j = 1757: u = 93347 + 1757*524288 = 921267363, B = 530650001170, arrivals 109/277. -/
theorem cell18_arrivals :
    iter 109 530650001170 = 1 ∧ iter 277 4775850010529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530650001170 ↔ P 4775850010529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 276, value 2. -/
theorem cell18_meet : iter 276 530650001170 = iter 276 4775850010529 := by
  decide +kernel
/-- Cell 28 at j = 1757: u = 409824419 + 1757*452984832 = 796304174243, B = 458671204364050, arrivals 255/255. -/
theorem cell28_arrivals :
    iter 255 458671204364050 = 1 ∧ iter 255 4128040839276449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458671204364050 ↔ P 4128040839276449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 107, value 2029340. -/
theorem cell28_meet : iter 107 458671204364050 = iter 107 4128040839276449 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1757: [0, 3, 8, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2024146 ≠ iter k 18217313 ∧
    iter k 16198930 ≠ iter k 145790369 ∧
    iter k 518401810 ≠ iter k 4665616289 ∧
    iter k 2072735506 ≠ iter k 18654619553 ∧
    iter k 4145966866 ≠ iter k 37313701793 ∧
    iter k 33168846610 ≠ iter k 298519619489 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1757
