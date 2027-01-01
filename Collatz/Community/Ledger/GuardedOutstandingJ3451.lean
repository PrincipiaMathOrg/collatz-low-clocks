set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3451.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3451, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3451 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3451.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3451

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










/-- Cell 0 at j = 3451: u = 0 + 3451*2 = 6902, B = 3975634, arrivals 111/84. -/
theorem cell0_arrivals :
    iter 111 3975634 = 1 ∧ iter 84 35780705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3975634 ↔ P 35780705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3975634 ≠ iter k 35780705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3451: u = 1 + 3451*4 = 13805, B = 7951762, arrivals 104/85. -/
theorem cell1_arrivals :
    iter 104 7951762 = 1 ∧ iter 85 71565857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7951762 ↔ P 71565857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7951762 ≠ iter k 71565857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3451: u = 7 + 3451*8 = 27615, B = 15906322, arrivals 89/86. -/
theorem cell2_arrivals :
    iter 89 15906322 = 1 ∧ iter 86 143156897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15906322 ↔ P 143156897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15906322 ≠ iter k 143156897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3451: u = 11 + 3451*16 = 55227, B = 31810834, arrivals 182/114. -/
theorem cell3_arrivals :
    iter 182 31810834 = 1 ∧ iter 114 286297505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31810834 ↔ P 286297505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 31810834 = iter 181 286297505 := by
  decide +kernel
/-- Cell 4 at j = 3451: u = 19 + 3451*32 = 110451, B = 63619858, arrivals 88/275. -/
theorem cell4_arrivals :
    iter 88 63619858 = 1 ∧ iter 275 572578721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63619858 ↔ P 572578721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63619858 ≠ iter k 572578721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3451: u = 3 + 3451*64 = 220867, B = 127219474, arrivals 116/192. -/
theorem cell5_arrivals :
    iter 116 127219474 = 1 ∧ iter 192 1144975265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127219474 ↔ P 1144975265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 127219474 = iter 191 1144975265 := by
  decide +kernel
/-- Cell 6 at j = 3451: u = 99 + 3451*128 = 441827, B = 254492434, arrivals 90/155. -/
theorem cell6_arrivals :
    iter 90 254492434 = 1 ∧ iter 155 2290431905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254492434 ↔ P 2290431905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 254492434 ≠ iter k 2290431905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3451: u = 35 + 3451*256 = 883491, B = 508890898, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 508890898 = 1 ∧ iter 156 4580018081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508890898 ↔ P 4580018081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 386875379. -/
theorem cell7_meet : iter 21 508890898 = iter 21 4580018081 := by
  decide +kernel
/-- Cell 8 at j = 3451: u = 419 + 3451*512 = 1767331, B = 1017982738, arrivals 122/95. -/
theorem cell8_arrivals :
    iter 122 1017982738 = 1 ∧ iter 95 9161844641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017982738 ↔ P 9161844641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1017982738 ≠ iter k 9161844641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3451: u = 675 + 3451*1024 = 3534499, B = 2035871506, arrivals 158/188. -/
theorem cell9_arrivals :
    iter 158 2035871506 = 1 ∧ iter 188 18322843553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2035871506 ↔ P 18322843553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 2035871506 = iter 187 18322843553 := by
  decide +kernel
/-- Cell 10 at j = 3451: u = 163 + 3451*2048 = 7067811, B = 4071059218, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 4071059218 = 1 ∧ iter 97 36639532961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4071059218 ↔ P 36639532961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 14523968. -/
theorem cell10_meet : iter 43 4071059218 = iter 43 36639532961 := by
  decide +kernel
/-- Cell 11 at j = 3451: u = 1187 + 3451*4096 = 14136483, B = 8142614290, arrivals 198/133. -/
theorem cell11_arrivals :
    iter 198 8142614290 = 1 ∧ iter 133 73283528609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8142614290 ↔ P 73283528609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8142614290 ≠ iter k 73283528609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3451: u = 7331 + 3451*8192 = 28277923, B = 16288083730, arrivals 172/199. -/
theorem cell12_arrivals :
    iter 172 16288083730 = 1 ∧ iter 199 146592753569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16288083730 ↔ P 146592753569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16288083730 ≠ iter k 146592753569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3451: u = 3235 + 3451*16384 = 56544419, B = 32569585426, arrivals 162/208. -/
theorem cell13_arrivals :
    iter 162 32569585426 = 1 ∧ iter 208 293126268833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32569585426 ↔ P 293126268833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 32569585426 = iter 207 293126268833 := by
  decide +kernel
/-- Cell 14 at j = 3451: u = 11427 + 3451*32768 = 113093795, B = 65142026002, arrivals 136/98. -/
theorem cell14_arrivals :
    iter 136 65142026002 = 1 ∧ iter 98 586278234017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65142026002 ↔ P 586278234017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 65142026002 = iter 135 586278234017 := by
  decide +kernel
/-- Cell 16 at j = 3451: u = 27811 + 3451*131072 = 452357283, B = 260557795090, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 260557795090 = 1 ∧ iter 176 2345020155809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260557795090 ↔ P 2345020155809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 515845028. -/
theorem cell16_meet : iter 28 260557795090 = iter 28 2345020155809 := by
  decide +kernel
/-- Cell 17 at j = 3451: u = 224419 + 3451*262144 = 904883363, B = 521212817170, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 521212817170 = 1 ∧ iter 131 4690915354529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521212817170 ↔ P 4690915354529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 309914309. -/
theorem cell17_meet : iter 44 521212817170 = iter 44 4690915354529 := by
  decide +kernel
/-- Cell 18 at j = 3451: u = 93347 + 3451*524288 = 1809411235, B = 1042220871442, arrivals 102/151. -/
theorem cell18_arrivals :
    iter 102 1042220871442 = 1 ∧ iter 151 9379987842977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042220871442 ↔ P 9379987842977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1042220871442 ≠ iter k 9379987842977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3451: u = 409824419 + 3451*452984832 = 1563660479651, B = 900668436279058, arrivals 302/191. -/
theorem cell28_arrivals :
    iter 302 900668436279058 = 1 ∧ iter 191 8106015926511521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900668436279058 ↔ P 8106015926511521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 900668436279058 ≠ iter k 8106015926511521 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3451: [0, 1, 2, 4, 6, 8, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3975634 ≠ iter k 35780705 ∧
    iter k 7951762 ≠ iter k 71565857 ∧
    iter k 15906322 ≠ iter k 143156897 ∧
    iter k 63619858 ≠ iter k 572578721 ∧
    iter k 254492434 ≠ iter k 2290431905 ∧
    iter k 1017982738 ≠ iter k 9161844641 ∧
    iter k 8142614290 ≠ iter k 73283528609 ∧
    iter k 16288083730 ≠ iter k 146592753569 ∧
    iter k 1042220871442 ≠ iter k 9379987842977 ∧
    iter k 900668436279058 ≠ iter k 8106015926511521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3451
