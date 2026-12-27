set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1569.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1569, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1569 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1569.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1569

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










/-- Cell 0 at j = 1569: u = 0 + 1569*2 = 3138, B = 1807570, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 1807570 = 1 ∧ iter 94 16268129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1807570 ↔ P 16268129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 70, value 692. -/
theorem cell0_meet : iter 70 1807570 = iter 70 16268129 := by
  decide +kernel
/-- Cell 1 at j = 1569: u = 1 + 1569*4 = 6277, B = 3615634, arrivals 171/87. -/
theorem cell1_arrivals :
    iter 171 3615634 = 1 ∧ iter 87 32540705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3615634 ↔ P 32540705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 170, value 2. -/
theorem cell1_meet : iter 170 3615634 = iter 170 32540705 := by
  decide +kernel
/-- Cell 2 at j = 1569: u = 7 + 1569*8 = 12559, B = 7234066, arrivals 50/88. -/
theorem cell2_arrivals :
    iter 50 7234066 = 1 ∧ iter 88 65106593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7234066 ↔ P 65106593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 7234066 = iter 87 65106593 := by
  decide +kernel
/-- Cell 3 at j = 1569: u = 11 + 1569*16 = 25115, B = 14466322, arrivals 154/173. -/
theorem cell3_arrivals :
    iter 154 14466322 = 1 ∧ iter 173 130196897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14466322 ↔ P 130196897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14466322 ≠ iter k 130196897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1569: u = 19 + 1569*32 = 50227, B = 28930834, arrivals 136/90. -/
theorem cell4_arrivals :
    iter 136 28930834 = 1 ∧ iter 90 260377505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28930834 ↔ P 260377505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 135, value 2. -/
theorem cell4_meet : iter 135 28930834 = iter 135 260377505 := by
  decide +kernel
/-- Cell 5 at j = 1569: u = 3 + 1569*64 = 100419, B = 57841426, arrivals 91/99. -/
theorem cell5_arrivals :
    iter 91 57841426 = 1 ∧ iter 99 520572833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57841426 ↔ P 520572833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 98, value 2. -/
theorem cell5_meet : iter 98 57841426 = iter 98 520572833 := by
  decide +kernel
/-- Cell 6 at j = 1569: u = 99 + 1569*128 = 200931, B = 115736338, arrivals 130/157. -/
theorem cell6_arrivals :
    iter 130 115736338 = 1 ∧ iter 157 1041627041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115736338 ↔ P 1041627041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 115736338 ≠ iter k 1041627041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1569: u = 35 + 1569*256 = 401699, B = 231378706, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 231378706 = 1 ∧ iter 93 2082408353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231378706 ↔ P 2082408353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 34745996. -/
theorem cell7_meet : iter 17 231378706 = iter 17 2082408353 := by
  decide +kernel
/-- Cell 8 at j = 1569: u = 419 + 1569*512 = 803747, B = 462958354, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 462958354 = 1 ∧ iter 151 4166625185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462958354 ↔ P 4166625185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 58659329. -/
theorem cell8_meet : iter 22 462958354 = iter 22 4166625185 := by
  decide +kernel
/-- Cell 9 at j = 1569: u = 675 + 1569*1024 = 1607331, B = 925822738, arrivals 179/103. -/
theorem cell9_arrivals :
    iter 179 925822738 = 1 ∧ iter 103 8332404641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925822738 ↔ P 8332404641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 178, value 2. -/
theorem cell9_meet : iter 178 925822738 = iter 178 8332404641 := by
  decide +kernel
/-- Cell 10 at j = 1569: u = 163 + 1569*2048 = 3213475, B = 1850961682, arrivals 96/172. -/
theorem cell10_arrivals :
    iter 96 1850961682 = 1 ∧ iter 172 16658655137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1850961682 ↔ P 16658655137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1850961682 = iter 171 16658655137 := by
  decide +kernel
/-- Cell 11 at j = 1569: u = 1187 + 1569*4096 = 6427811, B = 3702419218, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 3702419218 = 1 ∧ iter 170 33321772961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3702419218 ↔ P 33321772961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 21157949. -/
theorem cell11_meet : iter 55 3702419218 = iter 55 33321772961 := by
  decide +kernel
/-- Cell 12 at j = 1569: u = 7331 + 1569*8192 = 12860579, B = 7407693586, arrivals 163/144. -/
theorem cell12_arrivals :
    iter 163 7407693586 = 1 ∧ iter 144 66669242273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7407693586 ↔ P 66669242273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7407693586 ≠ iter k 66669242273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1569: u = 3235 + 1569*16384 = 25709731, B = 14808805138, arrivals 145/229. -/
theorem cell13_arrivals :
    iter 145 14808805138 = 1 ∧ iter 229 133279246241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14808805138 ↔ P 133279246241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 228, value 2. -/
theorem cell13_meet : iter 228 14808805138 = iter 228 133279246241 := by
  decide +kernel
/-- Cell 14 at j = 1569: u = 11427 + 1569*32768 = 51424419, B = 29620465426, arrivals 146/241. -/
theorem cell14_arrivals :
    iter 146 29620465426 = 1 ∧ iter 241 266584188833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29620465426 ↔ P 266584188833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29620465426 ≠ iter k 266584188833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1569: u = 27811 + 1569*131072 = 205679779, B = 118471552786, arrivals 148/205. -/
theorem cell16_arrivals :
    iter 148 118471552786 = 1 ∧ iter 205 1066243975073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118471552786 ↔ P 1066243975073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 118471552786 ≠ iter k 1066243975073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1569: u = 224419 + 1569*262144 = 411528355, B = 237040332562, arrivals 111/149. -/
theorem cell17_arrivals :
    iter 111 237040332562 = 1 ∧ iter 149 2133362993057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237040332562 ↔ P 2133362993057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 237040332562 = iter 148 2133362993057 := by
  decide +kernel
/-- Cell 18 at j = 1569: u = 93347 + 1569*524288 = 822701219, B = 473875902226, arrivals 207/234. -/
theorem cell18_arrivals :
    iter 207 473875902226 = 1 ∧ iter 234 4264883120033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473875902226 ↔ P 4264883120033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 473875902226 ≠ iter k 4264883120033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1569: u = 409824419 + 1569*452984832 = 711143025827, B = 409618382876434, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 409618382876434 = 1 ∧ iter 239 3686565445887905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409618382876434 ↔ P 3686565445887905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 4882206995. -/
theorem cell28_meet : iter 75 409618382876434 = iter 75 3686565445887905 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1569: [3, 6, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14466322 ≠ iter k 130196897 ∧
    iter k 115736338 ≠ iter k 1041627041 ∧
    iter k 7407693586 ≠ iter k 66669242273 ∧
    iter k 29620465426 ≠ iter k 266584188833 ∧
    iter k 118471552786 ≠ iter k 1066243975073 ∧
    iter k 473875902226 ≠ iter k 4264883120033 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1569
