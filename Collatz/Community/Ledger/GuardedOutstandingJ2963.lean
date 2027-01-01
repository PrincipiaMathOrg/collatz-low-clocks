set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2963.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2963, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2963 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2963.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2963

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










/-- Cell 0 at j = 2963: u = 0 + 2963*2 = 5926, B = 3413458, arrivals 55/55. -/
theorem cell0_arrivals :
    iter 55 3413458 = 1 ∧ iter 55 30721121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3413458 ↔ P 30721121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 452. -/
theorem cell0_meet : iter 43 3413458 = iter 43 30721121 := by
  decide +kernel
/-- Cell 1 at j = 2963: u = 1 + 2963*4 = 11853, B = 6827410, arrivals 72/99. -/
theorem cell1_arrivals :
    iter 72 6827410 = 1 ∧ iter 99 61446689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6827410 ↔ P 61446689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6827410 ≠ iter k 61446689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2963: u = 7 + 2963*8 = 23711, B = 13657618, arrivals 62/100. -/
theorem cell2_arrivals :
    iter 62 13657618 = 1 ∧ iter 100 122918561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13657618 ↔ P 122918561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 13657618 = iter 99 122918561 := by
  decide +kernel
/-- Cell 3 at j = 2963: u = 11 + 2963*16 = 47419, B = 27313426, arrivals 74/158. -/
theorem cell3_arrivals :
    iter 74 27313426 = 1 ∧ iter 158 245820833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27313426 ↔ P 245820833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 27313426 = iter 157 245820833 := by
  decide +kernel
/-- Cell 4 at j = 2963: u = 19 + 2963*32 = 94835, B = 54625042, arrivals 91/102. -/
theorem cell4_arrivals :
    iter 91 54625042 = 1 ∧ iter 102 491625377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54625042 ↔ P 491625377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54625042 ≠ iter k 491625377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2963: u = 3 + 2963*64 = 189635, B = 109229842, arrivals 92/233. -/
theorem cell5_arrivals :
    iter 92 109229842 = 1 ∧ iter 233 983068577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109229842 ↔ P 983068577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109229842 ≠ iter k 983068577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2963: u = 99 + 2963*128 = 379363, B = 218513170, arrivals 145/93. -/
theorem cell6_arrivals :
    iter 145 218513170 = 1 ∧ iter 93 1966618529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218513170 ↔ P 1966618529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 218513170 = iter 144 1966618529 := by
  decide +kernel
/-- Cell 7 at j = 2963: u = 35 + 2963*256 = 758563, B = 436932370, arrivals 235/235. -/
theorem cell7_arrivals :
    iter 235 436932370 = 1 ∧ iter 235 3932391329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436932370 ↔ P 3932391329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 147631187. -/
theorem cell7_meet : iter 19 436932370 = iter 19 3932391329 := by
  decide +kernel
/-- Cell 8 at j = 2963: u = 419 + 2963*512 = 1517475, B = 874065682, arrivals 79/106. -/
theorem cell8_arrivals :
    iter 79 874065682 = 1 ∧ iter 106 7866591137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874065682 ↔ P 7866591137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 874065682 ≠ iter k 7866591137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2963: u = 675 + 2963*1024 = 3034787, B = 1748037394, arrivals 80/148. -/
theorem cell9_arrivals :
    iter 80 1748037394 = 1 ∧ iter 148 15732336545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1748037394 ↔ P 15732336545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 1748037394 = iter 147 15732336545 := by
  decide +kernel
/-- Cell 10 at j = 2963: u = 163 + 2963*2048 = 6068387, B = 3495390994, arrivals 173/184. -/
theorem cell10_arrivals :
    iter 173 3495390994 = 1 ∧ iter 184 31458518945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3495390994 ↔ P 31458518945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3495390994 ≠ iter k 31458518945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2963: u = 1187 + 2963*4096 = 12137635, B = 6991277842, arrivals 147/98. -/
theorem cell11_arrivals :
    iter 147 6991277842 = 1 ∧ iter 98 62921500577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6991277842 ↔ P 62921500577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6991277842 ≠ iter k 62921500577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2963: u = 7331 + 2963*8192 = 24280227, B = 13985410834, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 13985410834 = 1 ∧ iter 156 125868697505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13985410834 ↔ P 125868697505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 20. -/
theorem cell12_meet : iter 150 13985410834 = iter 150 125868697505 := by
  decide +kernel
/-- Cell 13 at j = 2963: u = 3235 + 2963*16384 = 48549027, B = 27964239634, arrivals 152/241. -/
theorem cell13_arrivals :
    iter 152 27964239634 = 1 ∧ iter 241 251678156705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27964239634 ↔ P 251678156705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27964239634 ≠ iter k 251678156705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2963: u = 11427 + 2963*32768 = 97103011, B = 55931334418, arrivals 112/253. -/
theorem cell14_arrivals :
    iter 112 55931334418 = 1 ∧ iter 253 503382009761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55931334418 ↔ P 503382009761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55931334418 ≠ iter k 503382009761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2963: u = 27811 + 2963*131072 = 388394147, B = 223715028754, arrivals 225/198. -/
theorem cell16_arrivals :
    iter 225 223715028754 = 1 ∧ iter 198 2013435258785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223715028754 ↔ P 2013435258785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 223715028754 ≠ iter k 2013435258785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2963: u = 224419 + 2963*262144 = 776957091, B = 447527284498, arrivals 161/226. -/
theorem cell17_arrivals :
    iter 161 447527284498 = 1 ∧ iter 226 4027745560481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447527284498 ↔ P 4027745560481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 447527284498 ≠ iter k 4027745560481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2963: u = 93347 + 2963*524288 = 1553558691, B = 894849806098, arrivals 89/273. -/
theorem cell18_arrivals :
    iter 89 894849806098 = 1 ∧ iter 273 8053648254881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894849806098 ↔ P 8053648254881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 894849806098 = iter 272 8053648254881 := by
  decide +kernel
/-- Cell 28 at j = 2963: u = 409824419 + 2963*452984832 = 1342603881635, B = 773339835821842, arrivals 197/316. -/
theorem cell28_arrivals :
    iter 197 773339835821842 = 1 ∧ iter 316 6960058522396577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773339835821842 ↔ P 6960058522396577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 773339835821842 ≠ iter k 6960058522396577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2963: [1, 4, 5, 8, 10, 11, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6827410 ≠ iter k 61446689 ∧
    iter k 54625042 ≠ iter k 491625377 ∧
    iter k 109229842 ≠ iter k 983068577 ∧
    iter k 874065682 ≠ iter k 7866591137 ∧
    iter k 3495390994 ≠ iter k 31458518945 ∧
    iter k 6991277842 ≠ iter k 62921500577 ∧
    iter k 27964239634 ≠ iter k 251678156705 ∧
    iter k 55931334418 ≠ iter k 503382009761 ∧
    iter k 223715028754 ≠ iter k 2013435258785 ∧
    iter k 447527284498 ≠ iter k 4027745560481 ∧
    iter k 773339835821842 ≠ iter k 6960058522396577 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2963
