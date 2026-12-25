set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 89.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 89, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 89 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 89.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ89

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










/-- Cell 0 at j = 89: u = 0 + 89*2 = 178, B = 102610, arrivals 112/104. -/
theorem cell0_arrivals :
    iter 112 102610 = 1 ∧ iter 104 923489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102610 ↔ P 923489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 102610 = iter 111 923489 := by
  decide +kernel
/-- Cell 1 at j = 89: u = 1 + 89*4 = 357, B = 205714, arrivals 113/56. -/
theorem cell1_arrivals :
    iter 113 205714 = 1 ∧ iter 56 1851425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205714 ↔ P 1851425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 205714 ≠ iter k 1851425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 89: u = 7 + 89*8 = 719, B = 414226, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 414226 = 1 ∧ iter 114 3728033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414226 ↔ P 3728033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 5327. -/
theorem cell2_meet : iter 57 414226 = iter 57 3728033 := by
  decide +kernel
/-- Cell 3 at j = 89: u = 11 + 89*16 = 1435, B = 826642, arrivals 96/153. -/
theorem cell3_arrivals :
    iter 96 826642 = 1 ∧ iter 153 7439777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826642 ↔ P 7439777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 826642 ≠ iter k 7439777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 89: u = 19 + 89*32 = 2867, B = 1651474, arrivals 97/219. -/
theorem cell4_arrivals :
    iter 97 1651474 = 1 ∧ iter 219 14863265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1651474 ↔ P 14863265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 218, value 2. -/
theorem cell4_meet : iter 218 1651474 = iter 218 14863265 := by
  decide +kernel
/-- Cell 5 at j = 89: u = 3 + 89*64 = 5699, B = 3282706, arrivals 155/136. -/
theorem cell5_arrivals :
    iter 155 3282706 = 1 ∧ iter 136 29544353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3282706 ↔ P 29544353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3282706 ≠ iter k 29544353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 89: u = 99 + 89*128 = 11491, B = 6618898, arrivals 99/126. -/
theorem cell6_arrivals :
    iter 99 6618898 = 1 ∧ iter 126 59570081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6618898 ↔ P 59570081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6618898 ≠ iter k 59570081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 89: u = 35 + 89*256 = 22819, B = 13143826, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 13143826 = 1 ∧ iter 130 118294433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13143826 ↔ P 118294433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1973801. -/
theorem cell7_meet : iter 17 13143826 = iter 17 118294433 := by
  decide +kernel
/-- Cell 8 at j = 89: u = 419 + 89*512 = 45987, B = 26488594, arrivals 128/66. -/
theorem cell8_arrivals :
    iter 128 26488594 = 1 ∧ iter 66 238397345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26488594 ↔ P 238397345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 26488594 = iter 127 238397345 := by
  decide +kernel
/-- Cell 9 at j = 89: u = 675 + 89*1024 = 91811, B = 52883218, arrivals 205/64. -/
theorem cell9_arrivals :
    iter 205 52883218 = 1 ∧ iter 64 475948961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52883218 ↔ P 475948961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 52883218 ≠ iter k 475948961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 89: u = 163 + 89*2048 = 182435, B = 105082642, arrivals 122/206. -/
theorem cell10_arrivals :
    iter 122 105082642 = 1 ∧ iter 206 945743777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105082642 ↔ P 945743777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 105082642 = iter 205 945743777 := by
  decide +kernel
/-- Cell 11 at j = 89: u = 1187 + 89*4096 = 365731, B = 210661138, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 210661138 = 1 ∧ iter 118 1895950241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210661138 ↔ P 1895950241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 7507100. -/
theorem cell11_meet : iter 27 210661138 = iter 27 1895950241 := by
  decide +kernel
/-- Cell 12 at j = 89: u = 7331 + 89*8192 = 736419, B = 424177426, arrivals 67/181. -/
theorem cell12_arrivals :
    iter 67 424177426 = 1 ∧ iter 181 3817596833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424177426 ↔ P 3817596833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 424177426 = iter 180 3817596833 := by
  decide +kernel
/-- Cell 13 at j = 89: u = 3235 + 89*16384 = 1461411, B = 841772818, arrivals 152/106. -/
theorem cell13_arrivals :
    iter 152 841772818 = 1 ∧ iter 106 7575955361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841772818 ↔ P 7575955361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 841772818 = iter 151 7575955361 := by
  decide +kernel
/-- Cell 14 at j = 89: u = 11427 + 89*32768 = 2927779, B = 1686400786, arrivals 107/248. -/
theorem cell14_arrivals :
    iter 107 1686400786 = 1 ∧ iter 248 15177607073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1686400786 ↔ P 15177607073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1686400786 ≠ iter k 15177607073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 89: u = 27811 + 89*131072 = 11693219, B = 6735294226, arrivals 212/109. -/
theorem cell16_arrivals :
    iter 212 6735294226 = 1 ∧ iter 109 60617648033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6735294226 ↔ P 60617648033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 6735294226 ≠ iter k 60617648033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 89: u = 224419 + 89*262144 = 23555235, B = 13567815442, arrivals 140/110. -/
theorem cell17_arrivals :
    iter 140 13567815442 = 1 ∧ iter 110 122110338977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13567815442 ↔ P 122110338977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 13567815442 = iter 139 122110338977 := by
  decide +kernel
/-- Cell 18 at j = 89: u = 93347 + 89*524288 = 46754979, B = 26930867986, arrivals 214/214. -/
theorem cell18_arrivals :
    iter 214 26930867986 = 1 ∧ iter 214 242377811873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26930867986 ↔ P 242377811873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 109937. -/
theorem cell18_meet : iter 113 26930867986 = iter 113 242377811873 := by
  decide +kernel
/-- Cell 28 at j = 89: u = 409824419 + 89*452984832 = 40725474467, B = 23457873293074, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 23457873293074 = 1 ∧ iter 146 211120859637665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23457873293074 ↔ P 211120859637665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 4898099612. -/
theorem cell28_meet : iter 36 23457873293074 = iter 36 211120859637665 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 89: [1, 3, 5, 6, 9, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 205714 ≠ iter k 1851425 ∧
    iter k 826642 ≠ iter k 7439777 ∧
    iter k 3282706 ≠ iter k 29544353 ∧
    iter k 6618898 ≠ iter k 59570081 ∧
    iter k 52883218 ≠ iter k 475948961 ∧
    iter k 1686400786 ≠ iter k 15177607073 ∧
    iter k 6735294226 ≠ iter k 60617648033 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ89
