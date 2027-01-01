set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3808.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3808, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3808 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3808.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3808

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










/-- Cell 0 at j = 3808: u = 0 + 3808*2 = 7616, B = 4386898, arrivals 138/184. -/
theorem cell0_arrivals :
    iter 138 4386898 = 1 ∧ iter 184 39482081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4386898 ↔ P 39482081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4386898 = iter 183 39482081 := by
  decide +kernel
/-- Cell 1 at j = 3808: u = 1 + 3808*4 = 15233, B = 8774290, arrivals 120/177. -/
theorem cell1_arrivals :
    iter 120 8774290 = 1 ∧ iter 177 78968609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8774290 ↔ P 78968609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8774290 ≠ iter k 78968609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3808: u = 7 + 3808*8 = 30471, B = 17551378, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 17551378 = 1 ∧ iter 102 157962401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17551378 ↔ P 157962401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 236. -/
theorem cell2_meet : iter 78 17551378 = iter 78 157962401 := by
  decide +kernel
/-- Cell 3 at j = 3808: u = 11 + 3808*16 = 60939, B = 35100946, arrivals 225/141. -/
theorem cell3_arrivals :
    iter 225 35100946 = 1 ∧ iter 141 315908513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35100946 ↔ P 315908513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 35100946 = iter 224 315908513 := by
  decide +kernel
/-- Cell 4 at j = 3808: u = 19 + 3808*32 = 121875, B = 70200082, arrivals 180/188. -/
theorem cell4_arrivals :
    iter 180 70200082 = 1 ∧ iter 188 631800737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70200082 ↔ P 631800737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 70200082 = iter 187 631800737 := by
  decide +kernel
/-- Cell 5 at j = 3808: u = 3 + 3808*64 = 243715, B = 140379922, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 140379922 = 1 ∧ iter 151 1263419297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140379922 ↔ P 1263419297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 1721. -/
theorem cell5_meet : iter 113 140379922 = iter 113 1263419297 := by
  decide +kernel
/-- Cell 6 at j = 3808: u = 99 + 3808*128 = 487523, B = 280813330, arrivals 120/171. -/
theorem cell6_arrivals :
    iter 120 280813330 = 1 ∧ iter 171 2527319969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280813330 ↔ P 2527319969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 280813330 ≠ iter k 2527319969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3808: u = 35 + 3808*256 = 974883, B = 561532690, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 561532690 = 1 ∧ iter 145 5053794209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561532690 ↔ P 5053794209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56216675. -/
theorem cell7_meet : iter 16 561532690 = iter 16 5053794209 := by
  decide +kernel
/-- Cell 8 at j = 3808: u = 419 + 3808*512 = 1950115, B = 1123266322, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 1123266322 = 1 ∧ iter 122 10109396897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123266322 ↔ P 10109396897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 84340100. -/
theorem cell8_meet : iter 18 1123266322 = iter 18 10109396897 := by
  decide +kernel
/-- Cell 9 at j = 3808: u = 675 + 3808*1024 = 3900067, B = 2246438674, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2246438674 = 1 ∧ iter 147 20217948065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2246438674 ↔ P 20217948065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 1267913. -/
theorem cell9_meet : iter 52 2246438674 = iter 52 20217948065 := by
  decide +kernel
/-- Cell 10 at j = 3808: u = 163 + 3808*2048 = 7798947, B = 4492193554, arrivals 91/156. -/
theorem cell10_arrivals :
    iter 91 4492193554 = 1 ∧ iter 156 40429741985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4492193554 ↔ P 40429741985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4492193554 ≠ iter k 40429741985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3808: u = 1187 + 3808*4096 = 15598755, B = 8984882962, arrivals 149/157. -/
theorem cell11_arrivals :
    iter 149 8984882962 = 1 ∧ iter 157 80863946657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8984882962 ↔ P 80863946657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 8984882962 = iter 156 80863946657 := by
  decide +kernel
/-- Cell 12 at j = 3808: u = 7331 + 3808*8192 = 31202467, B = 17972621074, arrivals 126/196. -/
theorem cell12_arrivals :
    iter 126 17972621074 = 1 ∧ iter 196 161753589665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17972621074 ↔ P 161753589665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17972621074 = iter 195 161753589665 := by
  decide +kernel
/-- Cell 13 at j = 3808: u = 3235 + 3808*16384 = 62393507, B = 35938660114, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 35938660114 = 1 ∧ iter 197 323447941025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35938660114 ↔ P 323447941025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 123, value 313328. -/
theorem cell13_meet : iter 123 35938660114 = iter 123 323447941025 := by
  decide +kernel
/-- Cell 14 at j = 3808: u = 11427 + 3808*32768 = 124791971, B = 71880175378, arrivals 236/128. -/
theorem cell14_arrivals :
    iter 236 71880175378 = 1 ∧ iter 128 646921578401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71880175378 ↔ P 646921578401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 71880175378 = iter 235 646921578401 := by
  decide +kernel
/-- Cell 16 at j = 3808: u = 27811 + 3808*131072 = 499149987, B = 287510392594, arrivals 200/192. -/
theorem cell16_arrivals :
    iter 200 287510392594 = 1 ∧ iter 192 2587593533345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287510392594 ↔ P 2587593533345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 287510392594 = iter 199 2587593533345 := by
  decide +kernel
/-- Cell 17 at j = 3808: u = 224419 + 3808*262144 = 998468771, B = 575118012178, arrivals 117/147. -/
theorem cell17_arrivals :
    iter 117 575118012178 = 1 ∧ iter 147 5176062109601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575118012178 ↔ P 5176062109601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 575118012178 = iter 146 5176062109601 := by
  decide +kernel
/-- Cell 18 at j = 3808: u = 93347 + 3808*524288 = 1996582051, B = 1150031261458, arrivals 164/118. -/
theorem cell18_arrivals :
    iter 164 1150031261458 = 1 ∧ iter 118 10350281353121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150031261458 ↔ P 10350281353121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1150031261458 = iter 163 10350281353121 := by
  decide +kernel
/-- Cell 28 at j = 3808: u = 409824419 + 3808*452984832 = 1725376064675, B = 993816613252882, arrivals 329/137. -/
theorem cell28_arrivals :
    iter 329 993816613252882 = 1 ∧ iter 137 8944349519275937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993816613252882 ↔ P 8944349519275937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 328, value 2. -/
theorem cell28_meet : iter 328 993816613252882 = iter 328 8944349519275937 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3808: [1, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8774290 ≠ iter k 78968609 ∧
    iter k 280813330 ≠ iter k 2527319969 ∧
    iter k 4492193554 ≠ iter k 40429741985 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3808
