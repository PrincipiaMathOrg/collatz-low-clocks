set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2699.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2699, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2699 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2699.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2699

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










/-- Cell 0 at j = 2699: u = 0 + 2699*2 = 5398, B = 3109330, arrivals 82/109. -/
theorem cell0_arrivals :
    iter 82 3109330 = 1 ∧ iter 109 27983969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3109330 ↔ P 27983969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3109330 ≠ iter k 27983969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2699: u = 1 + 2699*4 = 10797, B = 6219154, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 6219154 = 1 ∧ iter 83 55972385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6219154 ↔ P 55972385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 5924. -/
theorem cell1_meet : iter 56 6219154 = iter 56 55972385 := by
  decide +kernel
/-- Cell 2 at j = 2699: u = 7 + 2699*8 = 21599, B = 12441106, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 12441106 = 1 ∧ iter 84 111969953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12441106 ↔ P 111969953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 2963. -/
theorem cell2_meet : iter 58 12441106 = iter 58 111969953 := by
  decide +kernel
/-- Cell 3 at j = 2699: u = 11 + 2699*16 = 43195, B = 24880402, arrivals 58/93. -/
theorem cell3_arrivals :
    iter 58 24880402 = 1 ∧ iter 93 223923617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24880402 ↔ P 223923617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24880402 ≠ iter k 223923617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2699: u = 19 + 2699*32 = 86387, B = 49758994, arrivals 86/113. -/
theorem cell4_arrivals :
    iter 86 49758994 = 1 ∧ iter 113 447830945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49758994 ↔ P 447830945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49758994 ≠ iter k 447830945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2699: u = 3 + 2699*64 = 172739, B = 99497746, arrivals 109/125. -/
theorem cell5_arrivals :
    iter 109 99497746 = 1 ∧ iter 125 895479713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99497746 ↔ P 895479713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 99497746 = iter 124 895479713 := by
  decide +kernel
/-- Cell 6 at j = 2699: u = 99 + 2699*128 = 345571, B = 199048978, arrivals 237/191. -/
theorem cell6_arrivals :
    iter 237 199048978 = 1 ∧ iter 191 1791440801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199048978 ↔ P 1791440801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 236, value 2. -/
theorem cell6_meet : iter 236 199048978 = iter 236 1791440801 := by
  decide +kernel
/-- Cell 7 at j = 2699: u = 35 + 2699*256 = 690979, B = 398003986, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 398003986 = 1 ∧ iter 127 3582035873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398003986 ↔ P 3582035873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 2396123. -/
theorem cell7_meet : iter 47 398003986 = iter 47 3582035873 := by
  decide +kernel
/-- Cell 8 at j = 2699: u = 419 + 2699*512 = 1382307, B = 796208914, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 796208914 = 1 ∧ iter 98 7165880225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796208914 ↔ P 7165880225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 6305249. -/
theorem cell8_meet : iter 26 796208914 = iter 26 7165880225 := by
  decide +kernel
/-- Cell 9 at j = 2699: u = 675 + 2699*1024 = 2764451, B = 1592323858, arrivals 99/240. -/
theorem cell9_arrivals :
    iter 99 1592323858 = 1 ∧ iter 240 14330914721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1592323858 ↔ P 14330914721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1592323858 ≠ iter k 14330914721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2699: u = 163 + 2699*2048 = 5527715, B = 3183963922, arrivals 114/203. -/
theorem cell10_arrivals :
    iter 114 3183963922 = 1 ∧ iter 203 28655675297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3183963922 ↔ P 28655675297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3183963922 ≠ iter k 28655675297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2699: u = 1187 + 2699*4096 = 11056291, B = 6368423698, arrivals 93/115. -/
theorem cell11_arrivals :
    iter 93 6368423698 = 1 ∧ iter 115 57315813281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6368423698 ↔ P 57315813281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 114, value 2. -/
theorem cell11_meet : iter 114 6368423698 = iter 114 57315813281 := by
  decide +kernel
/-- Cell 12 at j = 2699: u = 7331 + 2699*8192 = 22117539, B = 12739702546, arrivals 116/216. -/
theorem cell12_arrivals :
    iter 116 12739702546 = 1 ∧ iter 216 114657322913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12739702546 ↔ P 114657322913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12739702546 = iter 215 114657322913 := by
  decide +kernel
/-- Cell 13 at j = 2699: u = 3235 + 2699*16384 = 44223651, B = 25472823058, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 25472823058 = 1 ∧ iter 117 229255407521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25472823058 ↔ P 229255407521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 713. -/
theorem cell13_meet : iter 98 25472823058 = iter 98 229255407521 := by
  decide +kernel
/-- Cell 14 at j = 2699: u = 11427 + 2699*32768 = 88452259, B = 50948501266, arrivals 207/207. -/
theorem cell14_arrivals :
    iter 207 50948501266 = 1 ∧ iter 207 458536511393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50948501266 ↔ P 458536511393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 113, value 623936. -/
theorem cell14_meet : iter 113 50948501266 = iter 113 458536511393 := by
  decide +kernel
/-- Cell 16 at j = 2699: u = 27811 + 2699*131072 = 353791139, B = 203783696146, arrivals 136/125. -/
theorem cell16_arrivals :
    iter 136 203783696146 = 1 ∧ iter 125 1834053265313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203783696146 ↔ P 1834053265313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 203783696146 ≠ iter k 1834053265313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2699: u = 224419 + 2699*262144 = 707751075, B = 407664619282, arrivals 121/210. -/
theorem cell17_arrivals :
    iter 121 407664619282 = 1 ∧ iter 210 3668981573537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407664619282 ↔ P 3668981573537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 407664619282 ≠ iter k 3668981573537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2699: u = 93347 + 2699*524288 = 1415146659, B = 815124475666, arrivals 249/249. -/
theorem cell18_arrivals :
    iter 249 815124475666 = 1 ∧ iter 249 7336120280993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815124475666 ↔ P 7336120280993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 123239. -/
theorem cell18_meet : iter 113 815124475666 = iter 113 7336120280993 := by
  decide +kernel
/-- Cell 28 at j = 2699: u = 409824419 + 2699*452984832 = 1223015885987, B = 704457150328594, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 704457150328594 = 1 ∧ iter 227 6340114352957345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704457150328594 ↔ P 6340114352957345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 138211778. -/
theorem cell28_meet : iter 73 704457150328594 = iter 73 6340114352957345 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2699: [0, 3, 4, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3109330 ≠ iter k 27983969 ∧
    iter k 24880402 ≠ iter k 223923617 ∧
    iter k 49758994 ≠ iter k 447830945 ∧
    iter k 1592323858 ≠ iter k 14330914721 ∧
    iter k 3183963922 ≠ iter k 28655675297 ∧
    iter k 203783696146 ≠ iter k 1834053265313 ∧
    iter k 407664619282 ≠ iter k 3668981573537 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2699
