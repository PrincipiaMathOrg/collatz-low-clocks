set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3740.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3740, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3740 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3740.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3740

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










/-- Cell 0 at j = 3740: u = 0 + 3740*2 = 7480, B = 4308562, arrivals 81/149. -/
theorem cell0_arrivals :
    iter 81 4308562 = 1 ∧ iter 149 38777057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4308562 ↔ P 38777057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4308562 = iter 148 38777057 := by
  decide +kernel
/-- Cell 1 at j = 3740: u = 1 + 3740*4 = 14961, B = 8617618, arrivals 85/82. -/
theorem cell1_arrivals :
    iter 85 8617618 = 1 ∧ iter 82 77558561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8617618 ↔ P 77558561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8617618 ≠ iter k 77558561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3740: u = 7 + 3740*8 = 29927, B = 17238034, arrivals 159/159. -/
theorem cell2_arrivals :
    iter 159 17238034 = 1 ∧ iter 159 155142305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17238034 ↔ P 155142305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 38918. -/
theorem cell2_meet : iter 50 17238034 = iter 50 155142305 := by
  decide +kernel
/-- Cell 3 at j = 3740: u = 11 + 3740*16 = 59851, B = 34474258, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 34474258 = 1 ∧ iter 160 310268321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34474258 ↔ P 310268321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 131339. -/
theorem cell3_meet : iter 54 34474258 = iter 54 310268321 := by
  decide +kernel
/-- Cell 4 at j = 3740: u = 19 + 3740*32 = 119699, B = 68946706, arrivals 161/134. -/
theorem cell4_arrivals :
    iter 161 68946706 = 1 ∧ iter 134 620520353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68946706 ↔ P 620520353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68946706 ≠ iter k 620520353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3740: u = 3 + 3740*64 = 239363, B = 137873170, arrivals 124/154. -/
theorem cell5_arrivals :
    iter 124 137873170 = 1 ∧ iter 154 1240858529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137873170 ↔ P 1240858529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 137873170 = iter 153 1240858529 := by
  decide +kernel
/-- Cell 6 at j = 3740: u = 99 + 3740*128 = 478819, B = 275799826, arrivals 144/139. -/
theorem cell6_arrivals :
    iter 144 275799826 = 1 ∧ iter 139 2482198433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275799826 ↔ P 2482198433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 275799826 ≠ iter k 2482198433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3740: u = 35 + 3740*256 = 957475, B = 551505682, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 551505682 = 1 ∧ iter 88 4963551137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551505682 ↔ P 4963551137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55212842. -/
theorem cell7_meet : iter 16 551505682 = iter 16 4963551137 := by
  decide +kernel
/-- Cell 8 at j = 3740: u = 419 + 3740*512 = 1915299, B = 1103212306, arrivals 141/127. -/
theorem cell8_arrivals :
    iter 141 1103212306 = 1 ∧ iter 127 9928910753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103212306 ↔ P 9928910753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 1103212306 = iter 140 9928910753 := by
  decide +kernel
/-- Cell 9 at j = 3740: u = 675 + 3740*1024 = 3830435, B = 2206330642, arrivals 139/177. -/
theorem cell9_arrivals :
    iter 139 2206330642 = 1 ∧ iter 177 19856975777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2206330642 ↔ P 19856975777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2206330642 = iter 176 19856975777 := by
  decide +kernel
/-- Cell 10 at j = 3740: u = 163 + 3740*2048 = 7659683, B = 4411977490, arrivals 143/83. -/
theorem cell10_arrivals :
    iter 143 4411977490 = 1 ∧ iter 83 39707797409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4411977490 ↔ P 39707797409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 4411977490 = iter 142 39707797409 := by
  decide +kernel
/-- Cell 11 at j = 3740: u = 1187 + 3740*4096 = 15320227, B = 8824450834, arrivals 160/95. -/
theorem cell11_arrivals :
    iter 160 8824450834 = 1 ∧ iter 95 79420057505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8824450834 ↔ P 79420057505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8824450834 ≠ iter k 79420057505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3740: u = 7331 + 3740*8192 = 30645411, B = 17651756818, arrivals 93/245. -/
theorem cell12_arrivals :
    iter 93 17651756818 = 1 ∧ iter 245 158865811361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17651756818 ↔ P 158865811361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 17651756818 = iter 244 158865811361 := by
  decide +kernel
/-- Cell 13 at j = 3740: u = 3235 + 3740*16384 = 61279395, B = 35296931602, arrivals 162/208. -/
theorem cell13_arrivals :
    iter 162 35296931602 = 1 ∧ iter 208 317672384417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35296931602 ↔ P 317672384417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 35296931602 = iter 207 317672384417 := by
  decide +kernel
/-- Cell 14 at j = 3740: u = 11427 + 3740*32768 = 122563747, B = 70596718354, arrivals 147/133. -/
theorem cell14_arrivals :
    iter 147 70596718354 = 1 ∧ iter 133 635370465185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70596718354 ↔ P 635370465185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 70596718354 = iter 146 635370465185 := by
  decide +kernel
/-- Cell 16 at j = 3740: u = 27811 + 3740*131072 = 490237091, B = 282376564498, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 282376564498 = 1 ∧ iter 127 2541389080481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282376564498 ↔ P 2541389080481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 265326203. -/
theorem cell16_meet : iter 37 282376564498 = iter 37 2541389080481 := by
  decide +kernel
/-- Cell 17 at j = 3740: u = 224419 + 3740*262144 = 980642979, B = 564850355986, arrivals 174/231. -/
theorem cell17_arrivals :
    iter 174 564850355986 = 1 ∧ iter 231 5083653203873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564850355986 ↔ P 5083653203873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 564850355986 ≠ iter k 5083653203873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3740: u = 93347 + 3740*524288 = 1960930467, B = 1129495949074, arrivals 129/129. -/
theorem cell18_arrivals :
    iter 129 1129495949074 = 1 ∧ iter 129 10165463541665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129495949074 ↔ P 10165463541665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 52589. -/
theorem cell18_meet : iter 83 1129495949074 = iter 83 10165463541665 := by
  decide +kernel
/-- Cell 28 at j = 3740: u = 409824419 + 3740*452984832 = 1694573096099, B = 976074103353106, arrivals 256/283. -/
theorem cell28_arrivals :
    iter 256 976074103353106 = 1 ∧ iter 283 8784666930177953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976074103353106 ↔ P 8784666930177953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 976074103353106 ≠ iter k 8784666930177953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3740: [1, 4, 6, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8617618 ≠ iter k 77558561 ∧
    iter k 68946706 ≠ iter k 620520353 ∧
    iter k 275799826 ≠ iter k 2482198433 ∧
    iter k 8824450834 ≠ iter k 79420057505 ∧
    iter k 564850355986 ≠ iter k 5083653203873 ∧
    iter k 976074103353106 ≠ iter k 8784666930177953 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3740
