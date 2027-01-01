set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 799.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 799, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 799 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 799.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ799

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










/-- Cell 0 at j = 799: u = 0 + 799*2 = 1598, B = 920530, arrivals 169/123. -/
theorem cell0_arrivals :
    iter 169 920530 = 1 ∧ iter 123 8284769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920530 ↔ P 8284769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 920530 = iter 168 8284769 := by
  decide +kernel
/-- Cell 1 at j = 799: u = 1 + 799*4 = 3197, B = 1841554, arrivals 48/86. -/
theorem cell1_arrivals :
    iter 48 1841554 = 1 ∧ iter 86 16573985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1841554 ↔ P 16573985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 1841554 = iter 85 16573985 := by
  decide +kernel
/-- Cell 2 at j = 799: u = 7 + 799*8 = 6399, B = 3685906, arrivals 95/87. -/
theorem cell2_arrivals :
    iter 95 3685906 = 1 ∧ iter 87 33173153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3685906 ↔ P 33173153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 3685906 = iter 94 33173153 := by
  decide +kernel
/-- Cell 3 at j = 799: u = 11 + 799*16 = 12795, B = 7370002, arrivals 172/134. -/
theorem cell3_arrivals :
    iter 172 7370002 = 1 ∧ iter 134 66330017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7370002 ↔ P 66330017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 7370002 = iter 171 66330017 := by
  decide +kernel
/-- Cell 4 at j = 799: u = 19 + 799*32 = 25587, B = 14738194, arrivals 89/78. -/
theorem cell4_arrivals :
    iter 89 14738194 = 1 ∧ iter 78 132643745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14738194 ↔ P 132643745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14738194 ≠ iter k 132643745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 799: u = 3 + 799*64 = 51139, B = 29456146, arrivals 174/174. -/
theorem cell5_arrivals :
    iter 174 29456146 = 1 ∧ iter 174 265105313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29456146 ↔ P 265105313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 186824. -/
theorem cell5_meet : iter 39 29456146 = iter 39 265105313 := by
  decide +kernel
/-- Cell 6 at j = 799: u = 99 + 799*128 = 102371, B = 58965778, arrivals 91/113. -/
theorem cell6_arrivals :
    iter 91 58965778 = 1 ∧ iter 113 530692001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58965778 ↔ P 530692001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 2. -/
theorem cell6_meet : iter 112 58965778 = iter 112 530692001 := by
  decide +kernel
/-- Cell 7 at j = 799: u = 35 + 799*256 = 204579, B = 117837586, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 117837586 = 1 ∧ iter 157 1060538273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117837586 ↔ P 1060538273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 26543396. -/
theorem cell7_meet : iter 18 117837586 = iter 18 1060538273 := by
  decide +kernel
/-- Cell 8 at j = 799: u = 419 + 799*512 = 409507, B = 235876114, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 235876114 = 1 ∧ iter 139 2122885025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235876114 ↔ P 2122885025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 3735848. -/
theorem cell8_meet : iter 25 235876114 = iter 25 2122885025 := by
  decide +kernel
/-- Cell 9 at j = 799: u = 675 + 799*1024 = 818851, B = 471658258, arrivals 102/178. -/
theorem cell9_arrivals :
    iter 102 471658258 = 1 ∧ iter 178 4244924321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471658258 ↔ P 4244924321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 471658258 = iter 177 4244924321 := by
  decide +kernel
/-- Cell 10 at j = 799: u = 163 + 799*2048 = 1636515, B = 942632722, arrivals 187/149. -/
theorem cell10_arrivals :
    iter 187 942632722 = 1 ∧ iter 149 8483694497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942632722 ↔ P 8483694497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 942632722 = iter 186 8483694497 := by
  decide +kernel
/-- Cell 11 at j = 799: u = 1187 + 799*4096 = 3273891, B = 1885761298, arrivals 272/207. -/
theorem cell11_arrivals :
    iter 272 1885761298 = 1 ∧ iter 207 16971851681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1885761298 ↔ P 16971851681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1885761298 ≠ iter k 16971851681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 799: u = 7331 + 799*8192 = 6552739, B = 3774377746, arrivals 105/135. -/
theorem cell12_arrivals :
    iter 105 3774377746 = 1 ∧ iter 135 33969399713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3774377746 ↔ P 33969399713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 3774377746 = iter 134 33969399713 := by
  decide +kernel
/-- Cell 13 at j = 799: u = 3235 + 799*16384 = 13094051, B = 7542173458, arrivals 266/106. -/
theorem cell13_arrivals :
    iter 266 7542173458 = 1 ∧ iter 106 67879561121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7542173458 ↔ P 67879561121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 265, value 2. -/
theorem cell13_meet : iter 265 7542173458 = iter 265 67879561121 := by
  decide +kernel
/-- Cell 14 at j = 799: u = 11427 + 799*32768 = 26193059, B = 15087202066, arrivals 202/183. -/
theorem cell14_arrivals :
    iter 202 15087202066 = 1 ∧ iter 183 135784818593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15087202066 ↔ P 135784818593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15087202066 ≠ iter k 135784818593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 799: u = 27811 + 799*131072 = 104754339, B = 60338499346, arrivals 139/231. -/
theorem cell16_arrivals :
    iter 139 60338499346 = 1 ∧ iter 231 543046494113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60338499346 ↔ P 543046494113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 60338499346 = iter 230 543046494113 := by
  decide +kernel
/-- Cell 17 at j = 799: u = 224419 + 799*262144 = 209677475, B = 120774225682, arrivals 110/140. -/
theorem cell17_arrivals :
    iter 110 120774225682 = 1 ∧ iter 140 1086968031137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120774225682 ↔ P 1086968031137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 120774225682 = iter 139 1086968031137 := by
  decide +kernel
/-- Cell 18 at j = 799: u = 93347 + 799*524288 = 418999459, B = 241343688466, arrivals 187/290. -/
theorem cell18_arrivals :
    iter 187 241343688466 = 1 ∧ iter 290 2172093196193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241343688466 ↔ P 2172093196193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 241343688466 ≠ iter k 2172093196193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 799: u = 409824419 + 799*452984832 = 362344705187, B = 208710550187794, arrivals 146/276. -/
theorem cell28_arrivals :
    iter 146 208710550187794 = 1 ∧ iter 276 1878394951690145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208710550187794 ↔ P 1878394951690145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 208710550187794 = iter 275 1878394951690145 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 799: [4, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14738194 ≠ iter k 132643745 ∧
    iter k 1885761298 ≠ iter k 16971851681 ∧
    iter k 15087202066 ≠ iter k 135784818593 ∧
    iter k 241343688466 ≠ iter k 2172093196193 :=
  ⟨cell4_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ799
