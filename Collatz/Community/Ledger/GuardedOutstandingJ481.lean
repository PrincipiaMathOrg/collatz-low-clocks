set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 481.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 481, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 481 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 481.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ481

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










/-- Cell 0 at j = 481: u = 0 + 481*2 = 962, B = 554194, arrivals 116/124. -/
theorem cell0_arrivals :
    iter 116 554194 = 1 ∧ iter 124 4987745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554194 ↔ P 4987745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 554194 = iter 123 4987745 := by
  decide +kernel
/-- Cell 1 at j = 481: u = 1 + 481*4 = 1925, B = 1108882, arrivals 136/144. -/
theorem cell1_arrivals :
    iter 136 1108882 = 1 ∧ iter 144 9979937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108882 ↔ P 9979937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 1108882 = iter 143 9979937 := by
  decide +kernel
/-- Cell 2 at j = 481: u = 7 + 481*8 = 3855, B = 2220562, arrivals 110/137. -/
theorem cell2_arrivals :
    iter 110 2220562 = 1 ∧ iter 137 19985057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2220562 ↔ P 19985057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2220562 ≠ iter k 19985057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 481: u = 11 + 481*16 = 7707, B = 4439314, arrivals 95/184. -/
theorem cell3_arrivals :
    iter 95 4439314 = 1 ∧ iter 184 39953825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4439314 ↔ P 39953825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4439314 ≠ iter k 39953825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 481: u = 19 + 481*32 = 15411, B = 8876818, arrivals 120/112. -/
theorem cell4_arrivals :
    iter 120 8876818 = 1 ∧ iter 112 79891361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8876818 ↔ P 79891361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 8876818 = iter 119 79891361 := by
  decide +kernel
/-- Cell 5 at j = 481: u = 3 + 481*64 = 30787, B = 17733394, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 17733394 = 1 ∧ iter 140 159600545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17733394 ↔ P 159600545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 88868. -/
theorem cell5_meet : iter 33 17733394 = iter 33 159600545 := by
  decide +kernel
/-- Cell 6 at j = 481: u = 99 + 481*128 = 61667, B = 35520274, arrivals 114/141. -/
theorem cell6_arrivals :
    iter 114 35520274 = 1 ∧ iter 141 319682465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35520274 ↔ P 319682465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 35520274 ≠ iter k 319682465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 481: u = 35 + 481*256 = 123171, B = 70946578, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 70946578 = 1 ∧ iter 161 638519201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70946578 ↔ P 638519201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 10654004. -/
theorem cell7_meet : iter 17 70946578 = iter 17 638519201 := by
  decide +kernel
/-- Cell 8 at j = 481: u = 419 + 481*512 = 246691, B = 142094098, arrivals 105/116. -/
theorem cell8_arrivals :
    iter 105 142094098 = 1 ∧ iter 116 1278846881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142094098 ↔ P 1278846881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 142094098 ≠ iter k 1278846881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 481: u = 675 + 481*1024 = 493219, B = 284094226, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 284094226 = 1 ∧ iter 101 2556848033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284094226 ↔ P 2556848033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 17998139. -/
theorem cell9_meet : iter 23 284094226 = iter 23 2556848033 := by
  decide +kernel
/-- Cell 10 at j = 481: u = 163 + 481*2048 = 985251, B = 567504658, arrivals 126/172. -/
theorem cell10_arrivals :
    iter 126 567504658 = 1 ∧ iter 172 5107541921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567504658 ↔ P 5107541921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 567504658 = iter 171 5107541921 := by
  decide +kernel
/-- Cell 11 at j = 481: u = 1187 + 481*4096 = 1971363, B = 1135505170, arrivals 154/103. -/
theorem cell11_arrivals :
    iter 154 1135505170 = 1 ∧ iter 103 10219546529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135505170 ↔ P 10219546529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1135505170 ≠ iter k 10219546529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 481: u = 7331 + 481*8192 = 3947683, B = 2273865490, arrivals 231/231. -/
theorem cell12_arrivals :
    iter 231 2273865490 = 1 ∧ iter 231 20464789409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2273865490 ↔ P 20464789409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 51455. -/
theorem cell12_meet : iter 82 2273865490 = iter 82 20464789409 := by
  decide +kernel
/-- Cell 13 at j = 481: u = 3235 + 481*16384 = 7883939, B = 4541148946, arrivals 194/194. -/
theorem cell13_arrivals :
    iter 194 4541148946 = 1 ∧ iter 194 40870340513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4541148946 ↔ P 40870340513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 854354. -/
theorem cell13_meet : iter 52 4541148946 = iter 52 40870340513 := by
  decide +kernel
/-- Cell 14 at j = 481: u = 11427 + 481*32768 = 15772835, B = 9085153042, arrivals 106/176. -/
theorem cell14_arrivals :
    iter 106 9085153042 = 1 ∧ iter 176 81766377377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9085153042 ↔ P 81766377377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 9085153042 = iter 175 81766377377 := by
  decide +kernel
/-- Cell 16 at j = 481: u = 27811 + 481*131072 = 63073443, B = 36330303250, arrivals 124/224. -/
theorem cell16_arrivals :
    iter 124 36330303250 = 1 ∧ iter 224 326972729249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36330303250 ↔ P 326972729249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 223, value 2. -/
theorem cell16_meet : iter 223 36330303250 = iter 223 326972729249 := by
  decide +kernel
/-- Cell 17 at j = 481: u = 224419 + 481*262144 = 126315683, B = 72757833490, arrivals 171/114. -/
theorem cell17_arrivals :
    iter 171 72757833490 = 1 ∧ iter 114 654820501409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72757833490 ↔ P 654820501409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 72757833490 ≠ iter k 654820501409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 481: u = 93347 + 481*524288 = 252275875, B = 145310904082, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 145310904082 = 1 ∧ iter 172 1307798136737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145310904082 ↔ P 1307798136737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 89, value 25688. -/
theorem cell18_meet : iter 89 145310904082 = iter 89 1307798136737 := by
  decide +kernel
/-- Cell 28 at j = 481: u = 409824419 + 481*452984832 = 218295528611, B = 125738224480018, arrivals 166/166. -/
theorem cell28_arrivals :
    iter 166 125738224480018 = 1 ∧ iter 166 1131644020320161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125738224480018 ↔ P 1131644020320161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 2778437. -/
theorem cell28_meet : iter 92 125738224480018 = iter 92 1131644020320161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 481: [2, 3, 6, 8, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2220562 ≠ iter k 19985057 ∧
    iter k 4439314 ≠ iter k 39953825 ∧
    iter k 35520274 ≠ iter k 319682465 ∧
    iter k 142094098 ≠ iter k 1278846881 ∧
    iter k 1135505170 ≠ iter k 10219546529 ∧
    iter k 72757833490 ≠ iter k 654820501409 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ481
