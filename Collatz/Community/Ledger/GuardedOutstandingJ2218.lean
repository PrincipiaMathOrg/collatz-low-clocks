set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2218.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2218, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2218 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2218.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2218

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










/-- Cell 0 at j = 2218: u = 0 + 2218*2 = 4436, B = 2555218, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 2555218 = 1 ∧ iter 123 22996961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2555218 ↔ P 22996961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 17543. -/
theorem cell0_meet : iter 69 2555218 = iter 69 22996961 := by
  decide +kernel
/-- Cell 1 at j = 2218: u = 1 + 2218*4 = 8873, B = 5110930, arrivals 208/78. -/
theorem cell1_arrivals :
    iter 208 5110930 = 1 ∧ iter 78 45998369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5110930 ↔ P 45998369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 207, value 2. -/
theorem cell1_meet : iter 207 5110930 = iter 207 45998369 := by
  decide +kernel
/-- Cell 2 at j = 2218: u = 7 + 2218*8 = 17751, B = 10224658, arrivals 125/125. -/
theorem cell2_arrivals :
    iter 125 10224658 = 1 ∧ iter 125 92021921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10224658 ↔ P 92021921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 59231. -/
theorem cell2_meet : iter 74 10224658 = iter 74 92021921 := by
  decide +kernel
/-- Cell 3 at j = 2218: u = 11 + 2218*16 = 35499, B = 20447506, arrivals 164/202. -/
theorem cell3_arrivals :
    iter 164 20447506 = 1 ∧ iter 202 184027553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20447506 ↔ P 184027553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 201, value 2. -/
theorem cell3_meet : iter 201 20447506 = iter 201 184027553 := by
  decide +kernel
/-- Cell 4 at j = 2218: u = 19 + 2218*32 = 70995, B = 40893202, arrivals 62/165. -/
theorem cell4_arrivals :
    iter 62 40893202 = 1 ∧ iter 165 368038817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40893202 ↔ P 368038817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40893202 ≠ iter k 368038817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2218: u = 3 + 2218*64 = 141955, B = 81766162, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 81766162 = 1 ∧ iter 128 735895457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81766162 ↔ P 735895457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 16652. -/
theorem cell5_meet : iter 82 81766162 = iter 82 735895457 := by
  decide +kernel
/-- Cell 6 at j = 2218: u = 99 + 2218*128 = 284003, B = 163585810, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 163585810 = 1 ∧ iter 148 1472272289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163585810 ↔ P 1472272289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 49, value 82073. -/
theorem cell6_meet : iter 49 163585810 = iter 49 1472272289 := by
  decide +kernel
/-- Cell 7 at j = 2218: u = 35 + 2218*256 = 567843, B = 327077650, arrivals 92/168. -/
theorem cell7_arrivals :
    iter 92 327077650 = 1 ∧ iter 168 2943698849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327077650 ↔ P 2943698849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 327077650 = iter 167 2943698849 := by
  decide +kernel
/-- Cell 8 at j = 2218: u = 419 + 2218*512 = 1136035, B = 654356242, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 654356242 = 1 ∧ iter 169 5889206177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654356242 ↔ P 5889206177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 165820952. -/
theorem cell8_meet : iter 21 654356242 = iter 21 5889206177 := by
  decide +kernel
/-- Cell 9 at j = 2218: u = 675 + 2218*1024 = 2271907, B = 1308618514, arrivals 170/235. -/
theorem cell9_arrivals :
    iter 170 1308618514 = 1 ∧ iter 235 11777566625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1308618514 ↔ P 11777566625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1308618514 ≠ iter k 11777566625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2218: u = 163 + 2218*2048 = 4542627, B = 2616553234, arrivals 133/147. -/
theorem cell10_arrivals :
    iter 133 2616553234 = 1 ∧ iter 147 23548979105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2616553234 ↔ P 23548979105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2616553234 = iter 146 23548979105 := by
  decide +kernel
/-- Cell 11 at j = 2218: u = 1187 + 2218*4096 = 9086115, B = 5233602322, arrivals 172/134. -/
theorem cell11_arrivals :
    iter 172 5233602322 = 1 ∧ iter 134 47102420897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5233602322 ↔ P 47102420897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5233602322 = iter 171 47102420897 := by
  decide +kernel
/-- Cell 12 at j = 2218: u = 7331 + 2218*8192 = 18177187, B = 10470059794, arrivals 135/230. -/
theorem cell12_arrivals :
    iter 135 10470059794 = 1 ∧ iter 230 94230538145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10470059794 ↔ P 94230538145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10470059794 ≠ iter k 94230538145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2218: u = 3235 + 2218*16384 = 36342947, B = 20933537554, arrivals 101/101. -/
theorem cell13_arrivals :
    iter 101 20933537554 = 1 ∧ iter 101 188401837985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20933537554 ↔ P 188401837985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 28006040. -/
theorem cell13_meet : iter 46 20933537554 = iter 46 188401837985 := by
  decide +kernel
/-- Cell 14 at j = 2218: u = 11427 + 2218*32768 = 72690851, B = 41869930258, arrivals 129/175. -/
theorem cell14_arrivals :
    iter 129 41869930258 = 1 ∧ iter 175 376829372321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41869930258 ↔ P 376829372321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 41869930258 = iter 174 376829372321 := by
  decide +kernel
/-- Cell 16 at j = 2218: u = 27811 + 2218*131072 = 290745507, B = 167469412114, arrivals 177/131. -/
theorem cell16_arrivals :
    iter 177 167469412114 = 1 ∧ iter 131 1507224709025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167469412114 ↔ P 1507224709025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 176, value 2. -/
theorem cell16_meet : iter 176 167469412114 = iter 176 1507224709025 := by
  decide +kernel
/-- Cell 17 at j = 2218: u = 224419 + 2218*262144 = 581659811, B = 335036051218, arrivals 140/235. -/
theorem cell17_arrivals :
    iter 140 335036051218 = 1 ∧ iter 235 3015324460961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335036051218 ↔ P 3015324460961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 335036051218 ≠ iter k 3015324460961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2218: u = 93347 + 2218*524288 = 1162964131, B = 669867339538, arrivals 155/155. -/
theorem cell18_arrivals :
    iter 155 669867339538 = 1 ∧ iter 155 6028806055841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669867339538 ↔ P 6028806055841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 336069524. -/
theorem cell18_meet : iter 49 669867339538 = iter 49 6028806055841 := by
  decide +kernel
/-- Cell 28 at j = 2218: u = 409824419 + 2218*452984832 = 1005130181795, B = 578954984714002, arrivals 249/268. -/
theorem cell28_arrivals :
    iter 249 578954984714002 = 1 ∧ iter 268 5210594862426017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578954984714002 ↔ P 5210594862426017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 578954984714002 ≠ iter k 5210594862426017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2218: [4, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 40893202 ≠ iter k 368038817 ∧
    iter k 1308618514 ≠ iter k 11777566625 ∧
    iter k 10470059794 ≠ iter k 94230538145 ∧
    iter k 335036051218 ≠ iter k 3015324460961 ∧
    iter k 578954984714002 ≠ iter k 5210594862426017 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2218
