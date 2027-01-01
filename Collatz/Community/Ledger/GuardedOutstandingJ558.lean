set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 558.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 558, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 558 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 558.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ558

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










/-- Cell 0 at j = 558: u = 0 + 558*2 = 1116, B = 642898, arrivals 121/121. -/
theorem cell0_arrivals :
    iter 121 642898 = 1 ∧ iter 121 5786081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642898 ↔ P 5786081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 103097. -/
theorem cell0_meet : iter 28 642898 = iter 28 5786081 := by
  decide +kernel
/-- Cell 1 at j = 558: u = 1 + 558*4 = 2233, B = 1286290, arrivals 122/52. -/
theorem cell1_arrivals :
    iter 122 1286290 = 1 ∧ iter 52 11576609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1286290 ↔ P 11576609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 1286290 = iter 121 11576609 := by
  decide +kernel
/-- Cell 2 at j = 558: u = 7 + 558*8 = 4471, B = 2575378, arrivals 85/134. -/
theorem cell2_arrivals :
    iter 85 2575378 = 1 ∧ iter 134 23178401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2575378 ↔ P 23178401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2575378 ≠ iter k 23178401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 558: u = 11 + 558*16 = 8939, B = 5148946, arrivals 124/124. -/
theorem cell3_arrivals :
    iter 124 5148946 = 1 ∧ iter 124 46340513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5148946 ↔ P 46340513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 62, value 167582. -/
theorem cell3_meet : iter 62 5148946 = iter 62 46340513 := by
  decide +kernel
/-- Cell 4 at j = 558: u = 19 + 558*32 = 17875, B = 10296082, arrivals 79/125. -/
theorem cell4_arrivals :
    iter 79 10296082 = 1 ∧ iter 125 92664737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10296082 ↔ P 92664737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 10296082 = iter 124 92664737 := by
  decide +kernel
/-- Cell 5 at j = 558: u = 3 + 558*64 = 35715, B = 20571922, arrivals 229/145. -/
theorem cell5_arrivals :
    iter 229 20571922 = 1 ∧ iter 145 185147297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20571922 ↔ P 185147297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 228, value 2. -/
theorem cell5_meet : iter 228 20571922 = iter 228 185147297 := by
  decide +kernel
/-- Cell 6 at j = 558: u = 99 + 558*128 = 71523, B = 41197330, arrivals 165/165. -/
theorem cell6_arrivals :
    iter 165 41197330 = 1 ∧ iter 165 370775969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41197330 ↔ P 370775969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 6986. -/
theorem cell6_meet : iter 68 41197330 = iter 68 370775969 := by
  decide +kernel
/-- Cell 7 at j = 558: u = 35 + 558*256 = 142883, B = 82300690, arrivals 128/147. -/
theorem cell7_arrivals :
    iter 128 82300690 = 1 ∧ iter 147 740706209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82300690 ↔ P 740706209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 82300690 ≠ iter k 740706209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 558: u = 419 + 558*512 = 286115, B = 164802322, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 164802322 = 1 ∧ iter 167 1483220897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164802322 ↔ P 1483220897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 18561197. -/
theorem cell8_meet : iter 19 164802322 = iter 19 1483220897 := by
  decide +kernel
/-- Cell 9 at j = 558: u = 675 + 558*1024 = 572067, B = 329510674, arrivals 92/168. -/
theorem cell9_arrivals :
    iter 92 329510674 = 1 ∧ iter 168 2965596065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329510674 ↔ P 2965596065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 329510674 = iter 167 2965596065 := by
  decide +kernel
/-- Cell 10 at j = 558: u = 163 + 558*2048 = 1142947, B = 658337554, arrivals 131/169. -/
theorem cell10_arrivals :
    iter 131 658337554 = 1 ∧ iter 169 5925037985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658337554 ↔ P 5925037985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 658337554 = iter 168 5925037985 := by
  decide +kernel
/-- Cell 11 at j = 558: u = 1187 + 558*4096 = 2286755, B = 1317170962, arrivals 62/159. -/
theorem cell11_arrivals :
    iter 62 1317170962 = 1 ∧ iter 159 11854538657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1317170962 ↔ P 11854538657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1317170962 ≠ iter k 11854538657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 558: u = 7331 + 558*8192 = 4578467, B = 2637197074, arrivals 152/133. -/
theorem cell12_arrivals :
    iter 152 2637197074 = 1 ∧ iter 133 23734773665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2637197074 ↔ P 23734773665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2637197074 ≠ iter k 23734773665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 558: u = 3235 + 558*16384 = 9145507, B = 5267812114, arrivals 99/153. -/
theorem cell13_arrivals :
    iter 99 5267812114 = 1 ∧ iter 153 47410309025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5267812114 ↔ P 47410309025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 2. -/
theorem cell13_meet : iter 152 5267812114 = iter 152 47410309025 := by
  decide +kernel
/-- Cell 14 at j = 558: u = 11427 + 558*32768 = 18295971, B = 10538479378, arrivals 135/238. -/
theorem cell14_arrivals :
    iter 135 10538479378 = 1 ∧ iter 238 94846314401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10538479378 ↔ P 94846314401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10538479378 ≠ iter k 94846314401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 558: u = 27811 + 558*131072 = 73165987, B = 42143608594, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 42143608594 = 1 ∧ iter 202 379292477345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42143608594 ↔ P 379292477345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 118796726. -/
theorem cell16_meet : iter 37 42143608594 = iter 37 379292477345 := by
  decide +kernel
/-- Cell 17 at j = 558: u = 224419 + 558*262144 = 146500771, B = 84384444178, arrivals 100/222. -/
theorem cell17_arrivals :
    iter 100 84384444178 = 1 ∧ iter 222 759459997601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84384444178 ↔ P 759459997601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 84384444178 = iter 221 759459997601 := by
  decide +kernel
/-- Cell 18 at j = 558: u = 93347 + 558*524288 = 292646051, B = 168564125458, arrivals 299/139. -/
theorem cell18_arrivals :
    iter 299 168564125458 = 1 ∧ iter 139 1517077129121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168564125458 ↔ P 1517077129121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 298, value 2. -/
theorem cell18_meet : iter 298 168564125458 = iter 298 1517077129121 := by
  decide +kernel
/-- Cell 28 at j = 558: u = 409824419 + 558*452984832 = 253175360675, B = 145829007748882, arrivals 228/190. -/
theorem cell28_arrivals :
    iter 228 145829007748882 = 1 ∧ iter 190 1312461069739937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145829007748882 ↔ P 1312461069739937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 145829007748882 = iter 227 1312461069739937 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 558: [2, 7, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2575378 ≠ iter k 23178401 ∧
    iter k 82300690 ≠ iter k 740706209 ∧
    iter k 1317170962 ≠ iter k 11854538657 ∧
    iter k 2637197074 ≠ iter k 23734773665 ∧
    iter k 10538479378 ≠ iter k 94846314401 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ558
