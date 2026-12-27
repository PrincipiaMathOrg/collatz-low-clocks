set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2637.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2637, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2637 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2637.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2637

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










/-- Cell 0 at j = 2637: u = 0 + 2637*2 = 5274, B = 3037906, arrivals 128/142. -/
theorem cell0_arrivals :
    iter 128 3037906 = 1 ∧ iter 142 27341153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3037906 ↔ P 27341153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 3037906 = iter 141 27341153 := by
  decide +kernel
/-- Cell 1 at j = 2637: u = 1 + 2637*4 = 10549, B = 6076306, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 6076306 = 1 ∧ iter 75 54686753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6076306 ↔ P 54686753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 77078. -/
theorem cell1_meet : iter 38 6076306 = iter 38 54686753 := by
  decide +kernel
/-- Cell 2 at j = 2637: u = 7 + 2637*8 = 21103, B = 12155410, arrivals 76/122. -/
theorem cell2_arrivals :
    iter 76 12155410 = 1 ∧ iter 122 109398689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12155410 ↔ P 109398689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 12155410 = iter 121 109398689 := by
  decide +kernel
/-- Cell 3 at j = 2637: u = 11 + 2637*16 = 42203, B = 24309010, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 24309010 = 1 ∧ iter 131 218781089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24309010 ↔ P 218781089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 4574. -/
theorem cell3_meet : iter 52 24309010 = iter 52 218781089 := by
  decide +kernel
/-- Cell 4 at j = 2637: u = 19 + 2637*32 = 84403, B = 48616210, arrivals 78/132. -/
theorem cell4_arrivals :
    iter 78 48616210 = 1 ∧ iter 132 437545889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48616210 ↔ P 437545889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 48616210 = iter 131 437545889 := by
  decide +kernel
/-- Cell 5 at j = 2637: u = 3 + 2637*64 = 168771, B = 97212178, arrivals 179/163. -/
theorem cell5_arrivals :
    iter 179 97212178 = 1 ∧ iter 163 874909601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97212178 ↔ P 874909601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 97212178 = iter 178 874909601 := by
  decide +kernel
/-- Cell 6 at j = 2637: u = 99 + 2637*128 = 337635, B = 194477842, arrivals 99/148. -/
theorem cell6_arrivals :
    iter 99 194477842 = 1 ∧ iter 148 1750300577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194477842 ↔ P 1750300577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194477842 ≠ iter k 1750300577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2637: u = 35 + 2637*256 = 675107, B = 388861714, arrivals 149/97. -/
theorem cell7_arrivals :
    iter 149 388861714 = 1 ∧ iter 97 3499755425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388861714 ↔ P 3499755425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 388861714 = iter 148 3499755425 := by
  decide +kernel
/-- Cell 8 at j = 2637: u = 419 + 2637*512 = 1350563, B = 777924370, arrivals 128/136. -/
theorem cell8_arrivals :
    iter 128 777924370 = 1 ∧ iter 136 7001319329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777924370 ↔ P 7001319329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 777924370 = iter 135 7001319329 := by
  decide +kernel
/-- Cell 9 at j = 2637: u = 675 + 2637*1024 = 2700963, B = 1555754770, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1555754770 = 1 ∧ iter 137 14001792929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1555754770 ↔ P 14001792929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 8930. -/
theorem cell9_meet : iter 103 1555754770 = iter 103 14001792929 := by
  decide +kernel
/-- Cell 10 at j = 2637: u = 163 + 2637*2048 = 5400739, B = 3110825746, arrivals 203/141. -/
theorem cell10_arrivals :
    iter 203 3110825746 = 1 ∧ iter 141 27997431713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3110825746 ↔ P 27997431713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3110825746 = iter 202 27997431713 := by
  decide +kernel
/-- Cell 11 at j = 2637: u = 1187 + 2637*4096 = 10802339, B = 6222147346, arrivals 169/139. -/
theorem cell11_arrivals :
    iter 169 6222147346 = 1 ∧ iter 139 55999326113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6222147346 ↔ P 55999326113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 6222147346 = iter 168 55999326113 := by
  decide +kernel
/-- Cell 12 at j = 2637: u = 7331 + 2637*8192 = 21609635, B = 12447149842, arrivals 105/105. -/
theorem cell12_arrivals :
    iter 105 12447149842 = 1 ∧ iter 105 112024348577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12447149842 ↔ P 112024348577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 72, value 43958. -/
theorem cell12_meet : iter 72 12447149842 = iter 72 112024348577 := by
  decide +kernel
/-- Cell 13 at j = 2637: u = 3235 + 2637*16384 = 43207843, B = 24887717650, arrivals 160/206. -/
theorem cell13_arrivals :
    iter 160 24887717650 = 1 ∧ iter 206 223989458849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24887717650 ↔ P 223989458849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 24887717650 = iter 205 223989458849 := by
  decide +kernel
/-- Cell 14 at j = 2637: u = 11427 + 2637*32768 = 86420643, B = 49778290450, arrivals 245/142. -/
theorem cell14_arrivals :
    iter 245 49778290450 = 1 ∧ iter 142 448004614049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49778290450 ↔ P 448004614049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49778290450 ≠ iter k 448004614049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2637: u = 27811 + 2637*131072 = 345664675, B = 199102852882, arrivals 174/182. -/
theorem cell16_arrivals :
    iter 174 199102852882 = 1 ∧ iter 182 1791925675937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199102852882 ↔ P 1791925675937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 199102852882 = iter 181 1791925675937 := by
  decide +kernel
/-- Cell 17 at j = 2637: u = 224419 + 2637*262144 = 691498147, B = 398302932754, arrivals 145/248. -/
theorem cell17_arrivals :
    iter 145 398302932754 = 1 ∧ iter 248 3584726394785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398302932754 ↔ P 3584726394785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 398302932754 ≠ iter k 3584726394785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2637: u = 93347 + 2637*524288 = 1382640803, B = 796401102610, arrivals 127/146. -/
theorem cell18_arrivals :
    iter 127 796401102610 = 1 ∧ iter 146 7167609923489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796401102610 ↔ P 7167609923489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 796401102610 ≠ iter k 7167609923489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2637: u = 409824419 + 2637*452984832 = 1194930826403, B = 688280156008210, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 688280156008210 = 1 ∧ iter 197 6194521404073889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688280156008210 ↔ P 6194521404073889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 63443. -/
theorem cell28_meet : iter 111 688280156008210 = iter 111 6194521404073889 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2637: [6, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 194477842 ≠ iter k 1750300577 ∧
    iter k 49778290450 ≠ iter k 448004614049 ∧
    iter k 398302932754 ≠ iter k 3584726394785 ∧
    iter k 796401102610 ≠ iter k 7167609923489 :=
  ⟨cell6_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2637
