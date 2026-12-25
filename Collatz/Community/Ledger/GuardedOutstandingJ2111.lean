set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2111.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2111, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2111 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2111.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2111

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










/-- Cell 0 at j = 2111: u = 0 + 2111*2 = 4222, B = 2431954, arrivals 80/96. -/
theorem cell0_arrivals :
    iter 80 2431954 = 1 ∧ iter 96 21887585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2431954 ↔ P 21887585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2431954 = iter 95 21887585 := by
  decide +kernel
/-- Cell 1 at j = 2111: u = 1 + 2111*4 = 8445, B = 4864402, arrivals 46/127. -/
theorem cell1_arrivals :
    iter 46 4864402 = 1 ∧ iter 127 43779617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4864402 ↔ P 43779617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4864402 ≠ iter k 43779617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2111: u = 7 + 2111*8 = 16895, B = 9731602, arrivals 155/71. -/
theorem cell2_arrivals :
    iter 155 9731602 = 1 ∧ iter 71 87584417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9731602 ↔ P 87584417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 9731602 = iter 154 87584417 := by
  decide +kernel
/-- Cell 3 at j = 2111: u = 11 + 2111*16 = 33787, B = 19461394, arrivals 156/80. -/
theorem cell3_arrivals :
    iter 156 19461394 = 1 ∧ iter 80 175152545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19461394 ↔ P 175152545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 19461394 = iter 155 175152545 := by
  decide +kernel
/-- Cell 4 at j = 2111: u = 19 + 2111*32 = 67571, B = 38920978, arrivals 133/92. -/
theorem cell4_arrivals :
    iter 133 38920978 = 1 ∧ iter 92 350288801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38920978 ↔ P 350288801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38920978 ≠ iter k 350288801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2111: u = 3 + 2111*64 = 135107, B = 77821714, arrivals 223/166. -/
theorem cell5_arrivals :
    iter 223 77821714 = 1 ∧ iter 166 700395425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77821714 ↔ P 700395425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77821714 ≠ iter k 700395425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2111: u = 99 + 2111*128 = 270307, B = 155696914, arrivals 159/86. -/
theorem cell6_arrivals :
    iter 159 155696914 = 1 ∧ iter 86 1401272225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155696914 ↔ P 1401272225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 155696914 ≠ iter k 1401272225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2111: u = 35 + 2111*256 = 540451, B = 311299858, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 311299858 = 1 ∧ iter 103 2801698721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311299858 ↔ P 2801698721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 70121558. -/
theorem cell7_meet : iter 18 311299858 = iter 18 2801698721 := by
  decide +kernel
/-- Cell 8 at j = 2111: u = 419 + 2111*512 = 1081251, B = 622800658, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 622800658 = 1 ∧ iter 123 5605205921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622800658 ↔ P 5605205921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 889769. -/
theorem cell8_meet : iter 57 622800658 = iter 57 5605205921 := by
  decide +kernel
/-- Cell 9 at j = 2111: u = 675 + 2111*1024 = 2162339, B = 1245507346, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1245507346 = 1 ∧ iter 143 11209566113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245507346 ↔ P 11209566113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 3949769. -/
theorem cell9_meet : iter 40 1245507346 = iter 40 11209566113 := by
  decide +kernel
/-- Cell 10 at j = 2111: u = 163 + 2111*2048 = 4323491, B = 2490330898, arrivals 125/155. -/
theorem cell10_arrivals :
    iter 125 2490330898 = 1 ∧ iter 155 22412978081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2490330898 ↔ P 22412978081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2490330898 = iter 154 22412978081 := by
  decide +kernel
/-- Cell 11 at j = 2111: u = 1187 + 2111*4096 = 8647843, B = 4981157650, arrivals 107/156. -/
theorem cell11_arrivals :
    iter 107 4981157650 = 1 ∧ iter 156 44830418849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4981157650 ↔ P 44830418849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4981157650 ≠ iter k 44830418849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2111: u = 7331 + 2111*8192 = 17300643, B = 9965170450, arrivals 127/230. -/
theorem cell12_arrivals :
    iter 127 9965170450 = 1 ∧ iter 230 89686534049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9965170450 ↔ P 89686534049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9965170450 ≠ iter k 89686534049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2111: u = 3235 + 2111*16384 = 34589859, B = 19923758866, arrivals 231/231. -/
theorem cell13_arrivals :
    iter 231 19923758866 = 1 ∧ iter 231 179313829793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19923758866 ↔ P 179313829793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 135, value 10307. -/
theorem cell13_meet : iter 135 19923758866 = iter 135 179313829793 := by
  decide +kernel
/-- Cell 14 at j = 2111: u = 11427 + 2111*32768 = 69184675, B = 39850372882, arrivals 94/259. -/
theorem cell14_arrivals :
    iter 94 39850372882 = 1 ∧ iter 259 358653355937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39850372882 ↔ P 358653355937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39850372882 ≠ iter k 358653355937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2111: u = 27811 + 2111*131072 = 276720803, B = 159391182610, arrivals 234/234. -/
theorem cell16_arrivals :
    iter 234 159391182610 = 1 ∧ iter 234 1434520643489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159391182610 ↔ P 1434520643489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 8433902. -/
theorem cell16_meet : iter 57 159391182610 = iter 57 1434520643489 := by
  decide +kernel
/-- Cell 17 at j = 2111: u = 224419 + 2111*262144 = 553610403, B = 318879592210, arrivals 170/235. -/
theorem cell17_arrivals :
    iter 170 318879592210 = 1 ∧ iter 235 2869916329889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318879592210 ↔ P 2869916329889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 318879592210 ≠ iter k 2869916329889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2111: u = 93347 + 2111*524288 = 1106865315, B = 637554421522, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 637554421522 = 1 ∧ iter 147 5737989793697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637554421522 ↔ P 5737989793697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 101, value 1624778. -/
theorem cell18_meet : iter 101 637554421522 = iter 101 5737989793697 := by
  decide +kernel
/-- Cell 28 at j = 2111: u = 409824419 + 2111*452984832 = 956660804771, B = 551036623548178, arrivals 236/222. -/
theorem cell28_arrivals :
    iter 236 551036623548178 = 1 ∧ iter 222 4959329611933601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551036623548178 ↔ P 4959329611933601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 551036623548178 = iter 235 4959329611933601 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2111: [1, 4, 5, 6, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4864402 ≠ iter k 43779617 ∧
    iter k 38920978 ≠ iter k 350288801 ∧
    iter k 77821714 ≠ iter k 700395425 ∧
    iter k 155696914 ≠ iter k 1401272225 ∧
    iter k 4981157650 ≠ iter k 44830418849 ∧
    iter k 9965170450 ≠ iter k 89686534049 ∧
    iter k 39850372882 ≠ iter k 358653355937 ∧
    iter k 318879592210 ≠ iter k 2869916329889 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2111
