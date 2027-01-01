set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 154.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 154, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 154 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 154.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ154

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










/-- Cell 0 at j = 154: u = 0 + 154*2 = 308, B = 177490, arrivals 65/154. -/
theorem cell0_arrivals :
    iter 65 177490 = 1 ∧ iter 154 1597409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177490 ↔ P 1597409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 177490 ≠ iter k 1597409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 154: u = 1 + 154*4 = 617, B = 355474, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 355474 = 1 ∧ iter 136 3199265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355474 ↔ P 3199265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 50672. -/
theorem cell1_meet : iter 25 355474 = iter 25 3199265 := by
  decide +kernel
/-- Cell 2 at j = 154: u = 7 + 154*8 = 1239, B = 713746, arrivals 53/129. -/
theorem cell2_arrivals :
    iter 53 713746 = 1 ∧ iter 129 6423713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713746 ↔ P 6423713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 713746 = iter 128 6423713 := by
  decide +kernel
/-- Cell 3 at j = 154: u = 11 + 154*16 = 2475, B = 1425682, arrivals 103/157. -/
theorem cell3_arrivals :
    iter 103 1425682 = 1 ∧ iter 157 12831137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1425682 ↔ P 12831137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 1425682 = iter 156 12831137 := by
  decide +kernel
/-- Cell 4 at j = 154: u = 19 + 154*32 = 4947, B = 2849554, arrivals 55/93. -/
theorem cell4_arrivals :
    iter 55 2849554 = 1 ∧ iter 93 25645985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2849554 ↔ P 25645985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 92, value 2. -/
theorem cell4_meet : iter 92 2849554 = iter 92 25645985 := by
  decide +kernel
/-- Cell 5 at j = 154: u = 3 + 154*64 = 9859, B = 5678866, arrivals 75/102. -/
theorem cell5_arrivals :
    iter 75 5678866 = 1 ∧ iter 102 51109793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5678866 ↔ P 51109793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5678866 ≠ iter k 51109793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 154: u = 99 + 154*128 = 19811, B = 11411218, arrivals 103/179. -/
theorem cell6_arrivals :
    iter 103 11411218 = 1 ∧ iter 179 102700961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11411218 ↔ P 102700961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 11411218 = iter 178 102700961 := by
  decide +kernel
/-- Cell 7 at j = 154: u = 35 + 154*256 = 39459, B = 22728466, arrivals 161/88. -/
theorem cell7_arrivals :
    iter 161 22728466 = 1 ∧ iter 88 204556193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22728466 ↔ P 204556193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 22728466 ≠ iter k 204556193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 154: u = 419 + 154*512 = 79267, B = 45657874, arrivals 162/143. -/
theorem cell8_arrivals :
    iter 162 45657874 = 1 ∧ iter 143 410920865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45657874 ↔ P 410920865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 45657874 ≠ iter k 410920865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 154: u = 675 + 154*1024 = 158371, B = 91221778, arrivals 163/74. -/
theorem cell9_arrivals :
    iter 163 91221778 = 1 ∧ iter 74 820996001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91221778 ↔ P 820996001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 91221778 ≠ iter k 820996001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 154: u = 163 + 154*2048 = 315555, B = 181759762, arrivals 99/91. -/
theorem cell10_arrivals :
    iter 99 181759762 = 1 ∧ iter 91 1635837857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181759762 ↔ P 1635837857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 98, value 2. -/
theorem cell10_meet : iter 98 181759762 = iter 98 1635837857 := by
  decide +kernel
/-- Cell 11 at j = 154: u = 1187 + 154*4096 = 631971, B = 364015378, arrivals 108/160. -/
theorem cell11_arrivals :
    iter 108 364015378 = 1 ∧ iter 160 3276138401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364015378 ↔ P 3276138401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 364015378 = iter 159 3276138401 := by
  decide +kernel
/-- Cell 12 at j = 154: u = 7331 + 154*8192 = 1268899, B = 730885906, arrivals 177/185. -/
theorem cell12_arrivals :
    iter 177 730885906 = 1 ∧ iter 185 6577973153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730885906 ↔ P 6577973153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 730885906 = iter 184 6577973153 := by
  decide +kernel
/-- Cell 13 at j = 154: u = 3235 + 154*16384 = 2526371, B = 1455189778, arrivals 167/178. -/
theorem cell13_arrivals :
    iter 167 1455189778 = 1 ∧ iter 178 13096708001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1455189778 ↔ P 13096708001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1455189778 ≠ iter k 13096708001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 154: u = 11427 + 154*32768 = 5057699, B = 2913234706, arrivals 130/95. -/
theorem cell14_arrivals :
    iter 130 2913234706 = 1 ∧ iter 95 26219112353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2913234706 ↔ P 26219112353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2913234706 ≠ iter k 26219112353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 154: u = 27811 + 154*131072 = 20212899, B = 11642629906, arrivals 151/181. -/
theorem cell16_arrivals :
    iter 151 11642629906 = 1 ∧ iter 181 104783669153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11642629906 ↔ P 104783669153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 11642629906 = iter 180 104783669153 := by
  decide +kernel
/-- Cell 17 at j = 154: u = 224419 + 154*262144 = 40594595, B = 23382486802, arrivals 171/179. -/
theorem cell17_arrivals :
    iter 171 23382486802 = 1 ∧ iter 179 210442381217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23382486802 ↔ P 210442381217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 23382486802 = iter 178 210442381217 := by
  decide +kernel
/-- Cell 18 at j = 154: u = 93347 + 154*524288 = 80833699, B = 46560210706, arrivals 88/256. -/
theorem cell18_arrivals :
    iter 88 46560210706 = 1 ∧ iter 256 419041896353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46560210706 ↔ P 419041896353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 46560210706 = iter 255 419041896353 := by
  decide +kernel
/-- Cell 28 at j = 154: u = 409824419 + 154*452984832 = 70169488547, B = 40417625403154, arrivals 215/185. -/
theorem cell28_arrivals :
    iter 215 40417625403154 = 1 ∧ iter 185 363758628628385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40417625403154 ↔ P 363758628628385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 40417625403154 = iter 214 363758628628385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 154: [0, 5, 7, 8, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 177490 ≠ iter k 1597409 ∧
    iter k 5678866 ≠ iter k 51109793 ∧
    iter k 22728466 ≠ iter k 204556193 ∧
    iter k 45657874 ≠ iter k 410920865 ∧
    iter k 91221778 ≠ iter k 820996001 ∧
    iter k 1455189778 ≠ iter k 13096708001 ∧
    iter k 2913234706 ≠ iter k 26219112353 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ154
