set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3836.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3836, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3836 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3836.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3836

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










/-- Cell 0 at j = 3836: u = 0 + 3836*2 = 7672, B = 4419154, arrivals 100/179. -/
theorem cell0_arrivals :
    iter 100 4419154 = 1 ∧ iter 179 39772385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4419154 ↔ P 39772385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4419154 ≠ iter k 39772385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3836: u = 1 + 3836*4 = 15345, B = 8838802, arrivals 120/82. -/
theorem cell1_arrivals :
    iter 120 8838802 = 1 ∧ iter 82 79549217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8838802 ↔ P 79549217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8838802 = iter 119 79549217 := by
  decide +kernel
/-- Cell 2 at j = 3836: u = 7 + 3836*8 = 30695, B = 17680402, arrivals 56/159. -/
theorem cell2_arrivals :
    iter 56 17680402 = 1 ∧ iter 159 159123617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17680402 ↔ P 159123617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17680402 ≠ iter k 159123617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3836: u = 11 + 3836*16 = 61387, B = 35358994, arrivals 84/206. -/
theorem cell3_arrivals :
    iter 84 35358994 = 1 ∧ iter 206 318230945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35358994 ↔ P 318230945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 35358994 = iter 205 318230945 := by
  decide +kernel
/-- Cell 4 at j = 3836: u = 19 + 3836*32 = 122771, B = 70716178, arrivals 131/85. -/
theorem cell4_arrivals :
    iter 131 70716178 = 1 ∧ iter 85 636445601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70716178 ↔ P 636445601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 70716178 = iter 130 636445601 := by
  decide +kernel
/-- Cell 5 at j = 3836: u = 3 + 3836*64 = 245507, B = 141412114, arrivals 135/162. -/
theorem cell5_arrivals :
    iter 135 141412114 = 1 ∧ iter 162 1272709025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141412114 ↔ P 1272709025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141412114 ≠ iter k 1272709025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3836: u = 99 + 3836*128 = 491107, B = 282877714, arrivals 209/71. -/
theorem cell6_arrivals :
    iter 209 282877714 = 1 ∧ iter 71 2545899425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282877714 ↔ P 2545899425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 282877714 = iter 208 2545899425 := by
  decide +kernel
/-- Cell 7 at j = 3836: u = 35 + 3836*256 = 982051, B = 565661458, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 565661458 = 1 ∧ iter 88 5090953121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565661458 ↔ P 5090953121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56630018. -/
theorem cell7_meet : iter 16 565661458 = iter 16 5090953121 := by
  decide +kernel
/-- Cell 8 at j = 3836: u = 419 + 3836*512 = 1964451, B = 1131523858, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1131523858 = 1 ∧ iter 135 10183714721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131523858 ↔ P 10183714721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 12758411. -/
theorem cell8_meet : iter 35 1131523858 = iter 35 10183714721 := by
  decide +kernel
/-- Cell 9 at j = 3836: u = 675 + 3836*1024 = 3928739, B = 2262953746, arrivals 90/147. -/
theorem cell9_arrivals :
    iter 90 2262953746 = 1 ∧ iter 147 20366583713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2262953746 ↔ P 20366583713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2262953746 ≠ iter k 20366583713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3836: u = 163 + 3836*2048 = 7856291, B = 4525223698, arrivals 189/167. -/
theorem cell10_arrivals :
    iter 189 4525223698 = 1 ∧ iter 167 40727013281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4525223698 ↔ P 40727013281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 4525223698 = iter 188 40727013281 := by
  decide +kernel
/-- Cell 11 at j = 3836: u = 1187 + 3836*4096 = 15713443, B = 9050943250, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 9050943250 = 1 ∧ iter 168 81458489249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9050943250 ↔ P 81458489249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 161269238. -/
theorem cell11_meet : iter 28 9050943250 = iter 28 81458489249 := by
  decide +kernel
/-- Cell 12 at j = 3836: u = 7331 + 3836*8192 = 31431843, B = 18104741650, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 18104741650 = 1 ∧ iter 169 162942674849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18104741650 ↔ P 162942674849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 20. -/
theorem cell12_meet : iter 163 18104741650 = iter 163 162942674849 := by
  decide +kernel
/-- Cell 13 at j = 3836: u = 3235 + 3836*16384 = 62852259, B = 36202901266, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 36202901266 = 1 ∧ iter 170 325826111393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36202901266 ↔ P 325826111393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 15324896. -/
theorem cell13_meet : iter 54 36202901266 = iter 54 325826111393 := by
  decide +kernel
/-- Cell 14 at j = 3836: u = 11427 + 3836*32768 = 125709475, B = 72408657682, arrivals 95/95. -/
theorem cell14_arrivals :
    iter 95 72408657682 = 1 ∧ iter 95 651677919137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72408657682 ↔ P 651677919137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 359192. -/
theorem cell14_meet : iter 62 72408657682 = iter 62 651677919137 := by
  decide +kernel
/-- Cell 16 at j = 3836: u = 27811 + 3836*131072 = 502820003, B = 289624321810, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 289624321810 = 1 ∧ iter 219 2606618896289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289624321810 ↔ P 2606618896289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 967595834. -/
theorem cell16_meet : iter 32 289624321810 = iter 32 2606618896289 := by
  decide +kernel
/-- Cell 17 at j = 3836: u = 224419 + 3836*262144 = 1005808803, B = 579345870610, arrivals 220/117. -/
theorem cell17_arrivals :
    iter 220 579345870610 = 1 ∧ iter 117 5214112835489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579345870610 ↔ P 5214112835489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 579345870610 ≠ iter k 5214112835489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3836: u = 93347 + 3836*524288 = 2011262115, B = 1158486978322, arrivals 137/148. -/
theorem cell18_arrivals :
    iter 137 1158486978322 = 1 ∧ iter 148 10426382804897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158486978322 ↔ P 10426382804897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1158486978322 ≠ iter k 10426382804897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3836: u = 409824419 + 3836*452984832 = 1738059639971, B = 1001122352623378, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1001122352623378 = 1 ∧ iter 226 9010101173610401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001122352623378 ↔ P 9010101173610401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 2913158. -/
theorem cell28_meet : iter 87 1001122352623378 = iter 87 9010101173610401 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3836: [0, 2, 5, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4419154 ≠ iter k 39772385 ∧
    iter k 17680402 ≠ iter k 159123617 ∧
    iter k 141412114 ≠ iter k 1272709025 ∧
    iter k 2262953746 ≠ iter k 20366583713 ∧
    iter k 579345870610 ≠ iter k 5214112835489 ∧
    iter k 1158486978322 ≠ iter k 10426382804897 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3836
