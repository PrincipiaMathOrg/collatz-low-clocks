set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2586.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2586, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2586 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2586.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2586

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










/-- Cell 0 at j = 2586: u = 0 + 2586*2 = 5172, B = 2979154, arrivals 139/185. -/
theorem cell0_arrivals :
    iter 139 2979154 = 1 ∧ iter 185 26812385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2979154 ↔ P 26812385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2979154 = iter 184 26812385 := by
  decide +kernel
/-- Cell 1 at j = 2586: u = 1 + 2586*4 = 10345, B = 5958802, arrivals 83/86. -/
theorem cell1_arrivals :
    iter 83 5958802 = 1 ∧ iter 86 53629217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5958802 ↔ P 53629217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5958802 ≠ iter k 53629217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2586: u = 7 + 2586*8 = 20695, B = 11920402, arrivals 84/122. -/
theorem cell2_arrivals :
    iter 84 11920402 = 1 ∧ iter 122 107283617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11920402 ↔ P 107283617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11920402 = iter 121 107283617 := by
  decide +kernel
/-- Cell 3 at j = 2586: u = 11 + 2586*16 = 41387, B = 23838994, arrivals 85/88. -/
theorem cell3_arrivals :
    iter 85 23838994 = 1 ∧ iter 88 214550945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23838994 ↔ P 214550945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23838994 ≠ iter k 214550945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2586: u = 19 + 2586*32 = 82771, B = 47676178, arrivals 89/124. -/
theorem cell4_arrivals :
    iter 89 47676178 = 1 ∧ iter 124 429085601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47676178 ↔ P 429085601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47676178 ≠ iter k 429085601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2586: u = 3 + 2586*64 = 165507, B = 95332114, arrivals 144/171. -/
theorem cell5_arrivals :
    iter 144 95332114 = 1 ∧ iter 171 857989025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95332114 ↔ P 857989025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95332114 ≠ iter k 857989025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2586: u = 99 + 2586*128 = 331107, B = 190717714, arrivals 153/164. -/
theorem cell6_arrivals :
    iter 153 190717714 = 1 ∧ iter 164 1716459425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190717714 ↔ P 1716459425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 190717714 ≠ iter k 1716459425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2586: u = 35 + 2586*256 = 662051, B = 381341458, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 381341458 = 1 ∧ iter 146 3432073121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381341458 ↔ P 3432073121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 6794723. -/
theorem cell7_meet : iter 28 381341458 = iter 28 3432073121 := by
  decide +kernel
/-- Cell 8 at j = 2586: u = 419 + 2586*512 = 1324451, B = 762883858, arrivals 258/258. -/
theorem cell8_arrivals :
    iter 258 762883858 = 1 ∧ iter 258 6865954721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762883858 ↔ P 6865954721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 2202070070. -/
theorem cell8_meet : iter 27 762883858 = iter 27 6865954721 := by
  decide +kernel
/-- Cell 9 at j = 2586: u = 675 + 2586*1024 = 2648739, B = 1525673746, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1525673746 = 1 ∧ iter 156 13731063713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1525673746 ↔ P 13731063713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 206431355. -/
theorem cell9_meet : iter 33 1525673746 = iter 33 13731063713 := by
  decide +kernel
/-- Cell 10 at j = 2586: u = 163 + 2586*2048 = 5296291, B = 3050663698, arrivals 92/168. -/
theorem cell10_arrivals :
    iter 92 3050663698 = 1 ∧ iter 168 27455973281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3050663698 ↔ P 27455973281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 3050663698 = iter 167 27455973281 := by
  decide +kernel
/-- Cell 11 at j = 2586: u = 1187 + 2586*4096 = 10593443, B = 6101823250, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 6101823250 = 1 ∧ iter 169 54916409249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6101823250 ↔ P 54916409249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 9092. -/
theorem cell11_meet : iter 78 6101823250 = iter 78 54916409249 := by
  decide +kernel
/-- Cell 12 at j = 2586: u = 7331 + 2586*8192 = 21191843, B = 12206501650, arrivals 159/132. -/
theorem cell12_arrivals :
    iter 159 12206501650 = 1 ∧ iter 132 109858514849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12206501650 ↔ P 109858514849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12206501650 ≠ iter k 109858514849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2586: u = 3235 + 2586*16384 = 42372259, B = 24406421266, arrivals 198/209. -/
theorem cell13_arrivals :
    iter 198 24406421266 = 1 ∧ iter 209 219657791393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24406421266 ↔ P 219657791393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24406421266 ≠ iter k 219657791393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2586: u = 11427 + 2586*32768 = 84749475, B = 48815697682, arrivals 180/199. -/
theorem cell14_arrivals :
    iter 180 48815697682 = 1 ∧ iter 199 439341279137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48815697682 ↔ P 439341279137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48815697682 ≠ iter k 439341279137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2586: u = 27811 + 2586*131072 = 338980003, B = 195252481810, arrivals 174/201. -/
theorem cell16_arrivals :
    iter 174 195252481810 = 1 ∧ iter 201 1757272336289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195252481810 ↔ P 1757272336289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 195252481810 ≠ iter k 1757272336289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2586: u = 224419 + 2586*262144 = 678128803, B = 390602190610, arrivals 175/164. -/
theorem cell17_arrivals :
    iter 175 390602190610 = 1 ∧ iter 164 3515419715489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390602190610 ↔ P 3515419715489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 390602190610 ≠ iter k 3515419715489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2586: u = 93347 + 2586*524288 = 1355902115, B = 780999618322, arrivals 176/222. -/
theorem cell18_arrivals :
    iter 176 780999618322 = 1 ∧ iter 222 7028996564897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780999618322 ↔ P 7028996564897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 780999618322 = iter 221 7028996564897 := by
  decide +kernel
/-- Cell 28 at j = 2586: u = 409824419 + 2586*452984832 = 1171828599971, B = 674973273583378, arrivals 170/143. -/
theorem cell28_arrivals :
    iter 170 674973273583378 = 1 ∧ iter 143 6074759462250401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674973273583378 ↔ P 6074759462250401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 674973273583378 ≠ iter k 6074759462250401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2586: [1, 3, 4, 5, 6, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5958802 ≠ iter k 53629217 ∧
    iter k 23838994 ≠ iter k 214550945 ∧
    iter k 47676178 ≠ iter k 429085601 ∧
    iter k 95332114 ≠ iter k 857989025 ∧
    iter k 190717714 ≠ iter k 1716459425 ∧
    iter k 12206501650 ≠ iter k 109858514849 ∧
    iter k 24406421266 ≠ iter k 219657791393 ∧
    iter k 48815697682 ≠ iter k 439341279137 ∧
    iter k 195252481810 ≠ iter k 1757272336289 ∧
    iter k 390602190610 ≠ iter k 3515419715489 ∧
    iter k 674973273583378 ≠ iter k 6074759462250401 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2586
