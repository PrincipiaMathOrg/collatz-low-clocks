set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1733.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1733, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1733 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1733.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1733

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










/-- Cell 0 at j = 1733: u = 0 + 1733*2 = 3466, B = 1996498, arrivals 64/148. -/
theorem cell0_arrivals :
    iter 64 1996498 = 1 ∧ iter 148 17968481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1996498 ↔ P 17968481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 1996498 = iter 147 17968481 := by
  decide +kernel
/-- Cell 1 at j = 1733: u = 1 + 1733*4 = 6933, B = 3993490, arrivals 84/111. -/
theorem cell1_arrivals :
    iter 84 3993490 = 1 ∧ iter 111 35941409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3993490 ↔ P 35941409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3993490 ≠ iter k 35941409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1733: u = 7 + 1733*8 = 13871, B = 7989778, arrivals 123/131. -/
theorem cell2_arrivals :
    iter 123 7989778 = 1 ∧ iter 131 71908001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7989778 ↔ P 71908001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 7989778 = iter 130 71908001 := by
  decide +kernel
/-- Cell 3 at j = 1733: u = 11 + 1733*16 = 27739, B = 15977746, arrivals 143/143. -/
theorem cell3_arrivals :
    iter 143 15977746 = 1 ∧ iter 143 143799713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15977746 ↔ P 143799713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 4223. -/
theorem cell3_meet : iter 42 15977746 = iter 42 143799713 := by
  decide +kernel
/-- Cell 4 at j = 1733: u = 19 + 1733*32 = 55475, B = 31953682, arrivals 152/152. -/
theorem cell4_arrivals :
    iter 152 31953682 = 1 ∧ iter 152 287583137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31953682 ↔ P 287583137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 38000. -/
theorem cell4_meet : iter 43 31953682 = iter 43 287583137 := by
  decide +kernel
/-- Cell 5 at j = 1733: u = 3 + 1733*64 = 110915, B = 63887122, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 63887122 = 1 ∧ iter 99 574984097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63887122 ↔ P 574984097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 1460369. -/
theorem cell5_meet : iter 53 63887122 = iter 53 574984097 := by
  decide +kernel
/-- Cell 6 at j = 1733: u = 99 + 1733*128 = 221923, B = 127827730, arrivals 168/165. -/
theorem cell6_arrivals :
    iter 168 127827730 = 1 ∧ iter 165 1150449569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127827730 ↔ P 1150449569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 127827730 ≠ iter k 1150449569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1733: u = 35 + 1733*256 = 443683, B = 255561490, arrivals 85/117. -/
theorem cell7_arrivals :
    iter 85 255561490 = 1 ∧ iter 117 2300053409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255561490 ↔ P 2300053409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 255561490 = iter 116 2300053409 := by
  decide +kernel
/-- Cell 8 at j = 1733: u = 419 + 1733*512 = 887715, B = 511323922, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 511323922 = 1 ∧ iter 167 4601915297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511323922 ↔ P 4601915297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 106, value 1100. -/
theorem cell8_meet : iter 106 511323922 = iter 106 4601915297 := by
  decide +kernel
/-- Cell 9 at j = 1733: u = 675 + 1733*1024 = 1775267, B = 1022553874, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 1022553874 = 1 ∧ iter 122 9202984865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022553874 ↔ P 9202984865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 9860933. -/
theorem cell9_meet : iter 59 1022553874 = iter 59 9202984865 := by
  decide +kernel
/-- Cell 10 at j = 1733: u = 163 + 1733*2048 = 3549347, B = 2044423954, arrivals 120/120. -/
theorem cell10_arrivals :
    iter 120 2044423954 = 1 ∧ iter 120 18399815585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2044423954 ↔ P 18399815585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 12836. -/
theorem cell10_meet : iter 68 2044423954 = iter 68 18399815585 := by
  decide +kernel
/-- Cell 11 at j = 1733: u = 1187 + 1733*4096 = 7099555, B = 4089343762, arrivals 121/189. -/
theorem cell11_arrivals :
    iter 121 4089343762 = 1 ∧ iter 189 36804093857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4089343762 ↔ P 36804093857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 4089343762 = iter 188 36804093857 := by
  decide +kernel
/-- Cell 12 at j = 1733: u = 7331 + 1733*8192 = 14204067, B = 8181542674, arrivals 133/133. -/
theorem cell12_arrivals :
    iter 133 8181542674 = 1 ∧ iter 133 73633884065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8181542674 ↔ P 73633884065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 85, value 1874405. -/
theorem cell12_meet : iter 85 8181542674 = iter 85 73633884065 := by
  decide +kernel
/-- Cell 13 at j = 1733: u = 3235 + 1733*16384 = 28396707, B = 16356503314, arrivals 172/161. -/
theorem cell13_arrivals :
    iter 172 16356503314 = 1 ∧ iter 161 147208529825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16356503314 ↔ P 147208529825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16356503314 ≠ iter k 147208529825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1733: u = 11427 + 1733*32768 = 56798371, B = 32715861778, arrivals 192/162. -/
theorem cell14_arrivals :
    iter 192 32715861778 = 1 ∧ iter 162 294442756001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32715861778 ↔ P 294442756001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 32715861778 = iter 191 294442756001 := by
  decide +kernel
/-- Cell 16 at j = 1733: u = 27811 + 1733*131072 = 227175587, B = 130853138194, arrivals 110/164. -/
theorem cell16_arrivals :
    iter 110 130853138194 = 1 ∧ iter 164 1177678243745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130853138194 ↔ P 1177678243745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 130853138194 = iter 163 1177678243745 := by
  decide +kernel
/-- Cell 17 at j = 1733: u = 224419 + 1733*262144 = 454519971, B = 261803503378, arrivals 184/268. -/
theorem cell17_arrivals :
    iter 184 261803503378 = 1 ∧ iter 268 2356231530401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261803503378 ↔ P 2356231530401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 267, value 2. -/
theorem cell17_meet : iter 267 261803503378 = iter 267 2356231530401 := by
  decide +kernel
/-- Cell 18 at j = 1733: u = 93347 + 1733*524288 = 908684451, B = 523402243858, arrivals 128/299. -/
theorem cell18_arrivals :
    iter 128 523402243858 = 1 ∧ iter 299 4710620194721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523402243858 ↔ P 4710620194721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 523402243858 ≠ iter k 4710620194721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1733: u = 409824419 + 1733*452984832 = 785432538275, B = 452409142046482, arrivals 217/209. -/
theorem cell28_arrivals :
    iter 217 452409142046482 = 1 ∧ iter 209 4071682278418337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452409142046482 ↔ P 4071682278418337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 452409142046482 = iter 216 4071682278418337 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1733: [1, 6, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3993490 ≠ iter k 35941409 ∧
    iter k 127827730 ≠ iter k 1150449569 ∧
    iter k 16356503314 ≠ iter k 147208529825 ∧
    iter k 523402243858 ≠ iter k 4710620194721 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1733
