set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 674.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 674, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 674 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 674.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ674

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










/-- Cell 0 at j = 674: u = 0 + 674*2 = 1348, B = 776530, arrivals 99/88. -/
theorem cell0_arrivals :
    iter 99 776530 = 1 ∧ iter 88 6988769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776530 ↔ P 6988769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 776530 ≠ iter k 6988769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 674: u = 1 + 674*4 = 2697, B = 1553554, arrivals 127/173. -/
theorem cell1_arrivals :
    iter 127 1553554 = 1 ∧ iter 173 13981985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1553554 ↔ P 13981985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 1553554 = iter 172 13981985 := by
  decide +kernel
/-- Cell 2 at j = 674: u = 7 + 674*8 = 5399, B = 3109906, arrivals 128/82. -/
theorem cell2_arrivals :
    iter 128 3109906 = 1 ∧ iter 82 27989153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3109906 ↔ P 27989153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 3109906 = iter 127 27989153 := by
  decide +kernel
/-- Cell 3 at j = 674: u = 11 + 674*16 = 10795, B = 6218002, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 6218002 = 1 ∧ iter 110 55962017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6218002 ↔ P 55962017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 997130. -/
theorem cell3_meet : iter 28 6218002 = iter 28 55962017 := by
  decide +kernel
/-- Cell 4 at j = 674: u = 19 + 674*32 = 21587, B = 12434194, arrivals 130/168. -/
theorem cell4_arrivals :
    iter 130 12434194 = 1 ∧ iter 168 111907745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12434194 ↔ P 111907745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 167, value 2. -/
theorem cell4_meet : iter 167 12434194 = iter 167 111907745 := by
  decide +kernel
/-- Cell 5 at j = 674: u = 3 + 674*64 = 43139, B = 24848146, arrivals 123/150. -/
theorem cell5_arrivals :
    iter 123 24848146 = 1 ∧ iter 150 223633313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24848146 ↔ P 223633313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24848146 ≠ iter k 223633313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 674: u = 99 + 674*128 = 86371, B = 49749778, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 49749778 = 1 ∧ iter 124 447748001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49749778 ↔ P 447748001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 399350. -/
theorem cell6_meet : iter 45 49749778 = iter 45 447748001 := by
  decide +kernel
/-- Cell 7 at j = 674: u = 35 + 674*256 = 172579, B = 99405586, arrivals 95/125. -/
theorem cell7_arrivals :
    iter 95 99405586 = 1 ∧ iter 125 894650273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99405586 ↔ P 894650273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 99405586 = iter 124 894650273 := by
  decide +kernel
/-- Cell 8 at j = 674: u = 419 + 674*512 = 345507, B = 199012114, arrivals 115/107. -/
theorem cell8_arrivals :
    iter 115 199012114 = 1 ∧ iter 107 1791109025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199012114 ↔ P 1791109025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 114, value 2. -/
theorem cell8_meet : iter 114 199012114 = iter 114 1791109025 := by
  decide +kernel
/-- Cell 9 at j = 674: u = 675 + 674*1024 = 690851, B = 397930258, arrivals 135/173. -/
theorem cell9_arrivals :
    iter 135 397930258 = 1 ∧ iter 173 3581372321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397930258 ↔ P 3581372321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 397930258 = iter 172 3581372321 := by
  decide +kernel
/-- Cell 10 at j = 674: u = 163 + 674*2048 = 1380515, B = 795176722, arrivals 128/155. -/
theorem cell10_arrivals :
    iter 128 795176722 = 1 ∧ iter 155 7156590497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795176722 ↔ P 7156590497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 795176722 ≠ iter k 7156590497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 674: u = 1187 + 674*4096 = 2761891, B = 1590849298, arrivals 240/175. -/
theorem cell11_arrivals :
    iter 240 1590849298 = 1 ∧ iter 175 14317643681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1590849298 ↔ P 14317643681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1590849298 ≠ iter k 14317643681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 674: u = 7331 + 674*8192 = 5528739, B = 3184553746, arrivals 100/176. -/
theorem cell12_arrivals :
    iter 100 3184553746 = 1 ∧ iter 176 28660983713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3184553746 ↔ P 28660983713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 3184553746 = iter 175 28660983713 := by
  decide +kernel
/-- Cell 13 at j = 674: u = 3235 + 674*16384 = 11046051, B = 6362525458, arrivals 204/204. -/
theorem cell13_arrivals :
    iter 204 6362525458 = 1 ∧ iter 204 57262729121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6362525458 ↔ P 57262729121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 863804. -/
theorem cell13_meet : iter 81 6362525458 = iter 81 57262729121 := by
  decide +kernel
/-- Cell 14 at j = 674: u = 11427 + 674*32768 = 22097059, B = 12727906066, arrivals 186/224. -/
theorem cell14_arrivals :
    iter 186 12727906066 = 1 ∧ iter 224 114551154593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12727906066 ↔ P 114551154593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 12727906066 = iter 223 114551154593 := by
  decide +kernel
/-- Cell 16 at j = 674: u = 27811 + 674*131072 = 88370339, B = 50901315346, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 50901315346 = 1 ∧ iter 104 458111838113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50901315346 ↔ P 458111838113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 255081656. -/
theorem cell16_meet : iter 33 50901315346 = iter 33 458111838113 := by
  decide +kernel
/-- Cell 17 at j = 674: u = 224419 + 674*262144 = 176909475, B = 101899857682, arrivals 124/219. -/
theorem cell17_arrivals :
    iter 124 101899857682 = 1 ∧ iter 219 917098719137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101899857682 ↔ P 917098719137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 101899857682 ≠ iter k 917098719137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 674: u = 93347 + 674*524288 = 353463459, B = 203594952466, arrivals 136/152. -/
theorem cell18_arrivals :
    iter 136 203594952466 = 1 ∧ iter 152 1832354572193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203594952466 ↔ P 1832354572193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 203594952466 = iter 151 1832354572193 := by
  decide +kernel
/-- Cell 28 at j = 674: u = 409824419 + 674*452984832 = 305721601187, B = 176095642283794, arrivals 141/252. -/
theorem cell28_arrivals :
    iter 141 176095642283794 = 1 ∧ iter 252 1584860780554145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176095642283794 ↔ P 1584860780554145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 176095642283794 ≠ iter k 1584860780554145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 674: [0, 5, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 776530 ≠ iter k 6988769 ∧
    iter k 24848146 ≠ iter k 223633313 ∧
    iter k 795176722 ≠ iter k 7156590497 ∧
    iter k 1590849298 ≠ iter k 14317643681 ∧
    iter k 101899857682 ≠ iter k 917098719137 ∧
    iter k 176095642283794 ≠ iter k 1584860780554145 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ674
