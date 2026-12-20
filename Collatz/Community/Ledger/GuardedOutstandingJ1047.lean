set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1047.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1047, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1047 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1047.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1047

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










/-- Cell 0 at j = 1047: u = 0 + 1047*2 = 2094, B = 1206226, arrivals 95/68. -/
theorem cell0_arrivals :
    iter 95 1206226 = 1 ∧ iter 68 10856033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206226 ↔ P 10856033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1206226 ≠ iter k 10856033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1047: u = 1 + 1047*4 = 4189, B = 2412946, arrivals 80/153. -/
theorem cell1_arrivals :
    iter 80 2412946 = 1 ∧ iter 153 21716513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2412946 ↔ P 21716513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2412946 ≠ iter k 21716513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1047: u = 7 + 1047*8 = 8383, B = 4828690, arrivals 154/97. -/
theorem cell2_arrivals :
    iter 154 4828690 = 1 ∧ iter 97 43458209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4828690 ↔ P 43458209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4828690 ≠ iter k 43458209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1047: u = 11 + 1047*16 = 16763, B = 9655570, arrivals 128/147. -/
theorem cell3_arrivals :
    iter 128 9655570 = 1 ∧ iter 147 86900129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9655570 ↔ P 86900129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9655570 ≠ iter k 86900129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1047: u = 19 + 1047*32 = 33523, B = 19309330, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 19309330 = 1 ∧ iter 156 173783969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19309330 ↔ P 173783969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 49, value 29063. -/
theorem cell4_meet : iter 49 19309330 = iter 49 173783969 := by
  decide +kernel
/-- Cell 5 at j = 1047: u = 3 + 1047*64 = 67011, B = 38598418, arrivals 100/157. -/
theorem cell5_arrivals :
    iter 100 38598418 = 1 ∧ iter 157 347385761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38598418 ↔ P 347385761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38598418 ≠ iter k 347385761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1047: u = 99 + 1047*128 = 134115, B = 77250322, arrivals 101/85. -/
theorem cell6_arrivals :
    iter 101 77250322 = 1 ∧ iter 85 695252897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77250322 ↔ P 695252897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 2. -/
theorem cell6_meet : iter 100 77250322 = iter 100 695252897 := by
  decide +kernel
/-- Cell 7 at j = 1047: u = 35 + 1047*256 = 268067, B = 154406674, arrivals 102/159. -/
theorem cell7_arrivals :
    iter 102 154406674 = 1 ∧ iter 159 1389660065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154406674 ↔ P 1389660065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 154406674 ≠ iter k 1389660065 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1047: u = 419 + 1047*512 = 536483, B = 309014290, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 309014290 = 1 ∧ iter 122 2781128609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309014290 ↔ P 2781128609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 15734. -/
theorem cell8_meet : iter 84 309014290 = iter 84 2781128609 := by
  decide +kernel
/-- Cell 9 at j = 1047: u = 675 + 1047*1024 = 1072803, B = 617934610, arrivals 104/142. -/
theorem cell9_arrivals :
    iter 104 617934610 = 1 ∧ iter 142 5561411489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617934610 ↔ P 5561411489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 617934610 = iter 141 5561411489 := by
  decide +kernel
/-- Cell 10 at j = 1047: u = 163 + 1047*2048 = 2144419, B = 1235185426, arrivals 78/124. -/
theorem cell10_arrivals :
    iter 78 1235185426 = 1 ∧ iter 124 11116668833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235185426 ↔ P 11116668833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 1235185426 = iter 123 11116668833 := by
  decide +kernel
/-- Cell 11 at j = 1047: u = 1187 + 1047*4096 = 4289699, B = 2470866706, arrivals 106/144. -/
theorem cell11_arrivals :
    iter 106 2470866706 = 1 ∧ iter 144 22237800353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2470866706 ↔ P 22237800353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 2470866706 = iter 143 22237800353 := by
  decide +kernel
/-- Cell 12 at j = 1047: u = 7331 + 1047*8192 = 8584355, B = 4944588562, arrivals 156/145. -/
theorem cell12_arrivals :
    iter 156 4944588562 = 1 ∧ iter 145 44501297057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4944588562 ↔ P 44501297057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4944588562 ≠ iter k 44501297057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1047: u = 3235 + 1047*16384 = 17157283, B = 9882595090, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 9882595090 = 1 ∧ iter 146 88943355809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9882595090 ↔ P 88943355809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 2657. -/
theorem cell13_meet : iter 109 9882595090 = iter 109 88943355809 := by
  decide +kernel
/-- Cell 14 at j = 1047: u = 11427 + 1047*32768 = 34319523, B = 19768045330, arrivals 177/147. -/
theorem cell14_arrivals :
    iter 177 19768045330 = 1 ∧ iter 147 177912407969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19768045330 ↔ P 177912407969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 19768045330 = iter 176 177912407969 := by
  decide +kernel
/-- Cell 16 at j = 1047: u = 27811 + 1047*131072 = 137260195, B = 79061872402, arrivals 149/168. -/
theorem cell16_arrivals :
    iter 149 79061872402 = 1 ∧ iter 168 711556851617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79061872402 ↔ P 711556851617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 79061872402 ≠ iter k 711556851617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1047: u = 224419 + 1047*262144 = 274689187, B = 158220971794, arrivals 131/112. -/
theorem cell17_arrivals :
    iter 131 158220971794 = 1 ∧ iter 112 1423988746145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158220971794 ↔ P 1423988746145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 158220971794 ≠ iter k 1423988746145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1047: u = 93347 + 1047*524288 = 549022883, B = 316237180690, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 316237180690 = 1 ∧ iter 151 2846134626209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316237180690 ↔ P 2846134626209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 1262. -/
theorem cell18_meet : iter 123 316237180690 = iter 123 2846134626209 := by
  decide +kernel
/-- Cell 28 at j = 1047: u = 409824419 + 1047*452984832 = 474684943523, B = 273418527469330, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 273418527469330 = 1 ∧ iter 186 2460766747223969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273418527469330 ↔ P 2460766747223969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 42818177711. -/
theorem cell28_meet : iter 38 273418527469330 = iter 38 2460766747223969 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1047: [0, 1, 2, 3, 5, 7, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1206226 ≠ iter k 10856033 ∧
    iter k 2412946 ≠ iter k 21716513 ∧
    iter k 4828690 ≠ iter k 43458209 ∧
    iter k 9655570 ≠ iter k 86900129 ∧
    iter k 38598418 ≠ iter k 347385761 ∧
    iter k 154406674 ≠ iter k 1389660065 ∧
    iter k 4944588562 ≠ iter k 44501297057 ∧
    iter k 79061872402 ≠ iter k 711556851617 ∧
    iter k 158220971794 ≠ iter k 1423988746145 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1047
