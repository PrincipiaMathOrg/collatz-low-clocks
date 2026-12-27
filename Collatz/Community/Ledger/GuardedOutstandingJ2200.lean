set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2200.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2200, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2200 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2200.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2200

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










/-- Cell 0 at j = 2200: u = 0 + 2200*2 = 4400, B = 2534482, arrivals 142/104. -/
theorem cell0_arrivals :
    iter 142 2534482 = 1 ∧ iter 104 22810337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2534482 ↔ P 22810337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2534482 = iter 141 22810337 := by
  decide +kernel
/-- Cell 1 at j = 2200: u = 1 + 2200*4 = 8801, B = 5069458, arrivals 162/162. -/
theorem cell1_arrivals :
    iter 162 5069458 = 1 ∧ iter 162 45625121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5069458 ↔ P 45625121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 270983. -/
theorem cell1_meet : iter 28 5069458 = iter 28 45625121 := by
  decide +kernel
/-- Cell 2 at j = 2200: u = 7 + 2200*8 = 17607, B = 10141714, arrivals 90/136. -/
theorem cell2_arrivals :
    iter 90 10141714 = 1 ∧ iter 136 91275425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10141714 ↔ P 91275425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 10141714 = iter 135 91275425 := by
  decide +kernel
/-- Cell 3 at j = 2200: u = 11 + 2200*16 = 35211, B = 20281618, arrivals 202/164. -/
theorem cell3_arrivals :
    iter 202 20281618 = 1 ∧ iter 164 182534561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20281618 ↔ P 182534561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 201, value 2. -/
theorem cell3_meet : iter 201 20281618 = iter 201 182534561 := by
  decide +kernel
/-- Cell 4 at j = 2200: u = 19 + 2200*32 = 70419, B = 40561426, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 40561426 = 1 ∧ iter 127 365052833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40561426 ↔ P 365052833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 2284157. -/
theorem cell4_meet : iter 20 40561426 = iter 20 365052833 := by
  decide +kernel
/-- Cell 5 at j = 2200: u = 3 + 2200*64 = 140803, B = 81102610, arrivals 77/269. -/
theorem cell5_arrivals :
    iter 77 81102610 = 1 ∧ iter 269 729923489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81102610 ↔ P 729923489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 268, value 2. -/
theorem cell5_meet : iter 268 81102610 = iter 268 729923489 := by
  decide +kernel
/-- Cell 6 at j = 2200: u = 99 + 2200*128 = 281699, B = 162258706, arrivals 129/213. -/
theorem cell6_arrivals :
    iter 129 162258706 = 1 ∧ iter 213 1460328353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162258706 ↔ P 1460328353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 212, value 2. -/
theorem cell6_meet : iter 212 162258706 = iter 212 1460328353 := by
  decide +kernel
/-- Cell 7 at j = 2200: u = 35 + 2200*256 = 563235, B = 324423442, arrivals 68/68. -/
theorem cell7_arrivals :
    iter 68 324423442 = 1 ∧ iter 68 2919810977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324423442 ↔ P 2919810977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32478977. -/
theorem cell7_meet : iter 16 324423442 = iter 16 2919810977 := by
  decide +kernel
/-- Cell 8 at j = 2200: u = 419 + 2200*512 = 1126819, B = 649047826, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 649047826 = 1 ∧ iter 169 5841430433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649047826 ↔ P 5841430433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 48733553. -/
theorem cell8_meet : iter 18 649047826 = iter 18 5841430433 := by
  decide +kernel
/-- Cell 9 at j = 2200: u = 675 + 2200*1024 = 2253475, B = 1298001682, arrivals 178/135. -/
theorem cell9_arrivals :
    iter 178 1298001682 = 1 ∧ iter 135 11682015137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1298001682 ↔ P 11682015137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1298001682 ≠ iter k 11682015137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2200: u = 163 + 2200*2048 = 4505763, B = 2595319570, arrivals 114/152. -/
theorem cell10_arrivals :
    iter 114 2595319570 = 1 ∧ iter 152 23357876129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2595319570 ↔ P 23357876129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2595319570 = iter 151 23357876129 := by
  decide +kernel
/-- Cell 11 at j = 2200: u = 1187 + 2200*4096 = 9012387, B = 5191134994, arrivals 172/134. -/
theorem cell11_arrivals :
    iter 172 5191134994 = 1 ∧ iter 134 46720214945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5191134994 ↔ P 46720214945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5191134994 = iter 171 46720214945 := by
  decide +kernel
/-- Cell 12 at j = 2200: u = 7331 + 2200*8192 = 18029731, B = 10385125138, arrivals 173/173. -/
theorem cell12_arrivals :
    iter 173 10385125138 = 1 ∧ iter 173 93466126241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10385125138 ↔ P 93466126241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 20. -/
theorem cell12_meet : iter 167 10385125138 = iter 167 93466126241 := by
  decide +kernel
/-- Cell 13 at j = 2200: u = 3235 + 2200*16384 = 36048035, B = 20763668242, arrivals 120/201. -/
theorem cell13_arrivals :
    iter 120 20763668242 = 1 ∧ iter 201 186873014177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20763668242 ↔ P 186873014177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20763668242 ≠ iter k 186873014177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2200: u = 11427 + 2200*32768 = 72101027, B = 41530191634, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 41530191634 = 1 ∧ iter 110 373771724705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41530191634 ↔ P 373771724705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 69373388. -/
theorem cell14_meet : iter 33 41530191634 = iter 33 373771724705 := by
  decide +kernel
/-- Cell 16 at j = 2200: u = 27811 + 2200*131072 = 288386211, B = 166110457618, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 166110457618 = 1 ∧ iter 204 1494994118561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166110457618 ↔ P 1494994118561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 8343101. -/
theorem cell16_meet : iter 65 166110457618 = iter 65 1494994118561 := by
  decide +kernel
/-- Cell 17 at j = 2200: u = 224419 + 2200*262144 = 576941219, B = 332318142226, arrivals 159/216. -/
theorem cell17_arrivals :
    iter 159 332318142226 = 1 ∧ iter 216 2990863280033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332318142226 ↔ P 2990863280033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 332318142226 ≠ iter k 2990863280033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2200: u = 93347 + 2200*524288 = 1153526947, B = 664431521554, arrivals 125/198. -/
theorem cell18_arrivals :
    iter 125 664431521554 = 1 ∧ iter 198 5979883693985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664431521554 ↔ P 5979883693985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 664431521554 ≠ iter k 5979883693985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2200: u = 409824419 + 2200*452984832 = 996976454819, B = 574258437975826, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 574258437975826 = 1 ∧ iter 249 5168325941782433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574258437975826 ↔ P 5168325941782433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 110, value 6251178365. -/
theorem cell28_meet : iter 110 574258437975826 = iter 110 5168325941782433 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2200: [9, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1298001682 ≠ iter k 11682015137 ∧
    iter k 20763668242 ≠ iter k 186873014177 ∧
    iter k 332318142226 ≠ iter k 2990863280033 ∧
    iter k 664431521554 ≠ iter k 5979883693985 :=
  ⟨cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2200
