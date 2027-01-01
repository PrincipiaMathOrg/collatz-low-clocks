set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3772.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3772, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3772 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3772.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3772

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










/-- Cell 0 at j = 3772: u = 0 + 3772*2 = 7544, B = 4345426, arrivals 138/119. -/
theorem cell0_arrivals :
    iter 138 4345426 = 1 ∧ iter 119 39108833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4345426 ↔ P 39108833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4345426 ≠ iter k 39108833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3772: u = 1 + 3772*4 = 15089, B = 8691346, arrivals 139/120. -/
theorem cell1_arrivals :
    iter 139 8691346 = 1 ∧ iter 120 78222113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8691346 ↔ P 78222113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8691346 ≠ iter k 78222113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3772: u = 7 + 3772*8 = 30183, B = 17385490, arrivals 148/159. -/
theorem cell2_arrivals :
    iter 148 17385490 = 1 ∧ iter 159 156469409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17385490 ↔ P 156469409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17385490 ≠ iter k 156469409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3772: u = 11 + 3772*16 = 60363, B = 34769170, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 34769170 = 1 ∧ iter 122 312922529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34769170 ↔ P 312922529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 191180. -/
theorem cell3_meet : iter 82 34769170 = iter 82 312922529 := by
  decide +kernel
/-- Cell 4 at j = 3772: u = 19 + 3772*32 = 120723, B = 69536530, arrivals 207/142. -/
theorem cell4_arrivals :
    iter 207 69536530 = 1 ∧ iter 142 625828769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69536530 ↔ P 625828769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69536530 ≠ iter k 625828769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3772: u = 3 + 3772*64 = 241411, B = 139052818, arrivals 162/108. -/
theorem cell5_arrivals :
    iter 162 139052818 = 1 ∧ iter 108 1251475361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139052818 ↔ P 1251475361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 139052818 = iter 161 1251475361 := by
  decide +kernel
/-- Cell 6 at j = 3772: u = 99 + 3772*128 = 482915, B = 278159122, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 278159122 = 1 ∧ iter 163 2503432097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278159122 ↔ P 2503432097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 11748089. -/
theorem cell6_meet : iter 22 278159122 = iter 22 2503432097 := by
  decide +kernel
/-- Cell 7 at j = 3772: u = 35 + 3772*256 = 965667, B = 556224274, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 556224274 = 1 ∧ iter 145 5006018465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556224274 ↔ P 5006018465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55685234. -/
theorem cell7_meet : iter 16 556224274 = iter 16 5006018465 := by
  decide +kernel
/-- Cell 8 at j = 3772: u = 419 + 3772*512 = 1931683, B = 1112649490, arrivals 138/146. -/
theorem cell8_arrivals :
    iter 138 1112649490 = 1 ∧ iter 146 10013845409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112649490 ↔ P 10013845409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1112649490 = iter 145 10013845409 := by
  decide +kernel
/-- Cell 9 at j = 3772: u = 675 + 3772*1024 = 3863203, B = 2225205010, arrivals 147/128. -/
theorem cell9_arrivals :
    iter 147 2225205010 = 1 ∧ iter 128 20026845089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2225205010 ↔ P 20026845089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2225205010 ≠ iter k 20026845089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3772: u = 163 + 3772*2048 = 7725219, B = 4449726226, arrivals 121/232. -/
theorem cell10_arrivals :
    iter 121 4449726226 = 1 ∧ iter 232 40047536033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4449726226 ↔ P 40047536033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4449726226 ≠ iter k 40047536033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3772: u = 1187 + 3772*4096 = 15451299, B = 8899948306, arrivals 214/252. -/
theorem cell11_arrivals :
    iter 214 8899948306 = 1 ∧ iter 252 80099534753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8899948306 ↔ P 80099534753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 8899948306 = iter 251 80099534753 := by
  decide +kernel
/-- Cell 12 at j = 3772: u = 7331 + 3772*8192 = 30907555, B = 17802751762, arrivals 158/234. -/
theorem cell12_arrivals :
    iter 158 17802751762 = 1 ∧ iter 234 160224765857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17802751762 ↔ P 160224765857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 17802751762 = iter 233 160224765857 := by
  decide +kernel
/-- Cell 13 at j = 3772: u = 3235 + 3772*16384 = 61803683, B = 35598921490, arrivals 243/243. -/
theorem cell13_arrivals :
    iter 243 35598921490 = 1 ∧ iter 243 320390293409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35598921490 ↔ P 320390293409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 13577618. -/
theorem cell13_meet : iter 70 35598921490 = iter 70 320390293409 := by
  decide +kernel
/-- Cell 14 at j = 3772: u = 11427 + 3772*32768 = 123612323, B = 71200698130, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 71200698130 = 1 ∧ iter 133 640806283169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71200698130 ↔ P 640806283169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 317162585. -/
theorem cell14_meet : iter 30 71200698130 = iter 30 640806283169 := by
  decide +kernel
/-- Cell 16 at j = 3772: u = 27811 + 3772*131072 = 494431395, B = 284792483602, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 284792483602 = 1 ∧ iter 173 2563132352417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284792483602 ↔ P 2563132352417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 634302209. -/
theorem cell16_meet : iter 31 284792483602 = iter 31 2563132352417 := by
  decide +kernel
/-- Cell 17 at j = 3772: u = 224419 + 3772*262144 = 989031587, B = 569682194194, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 569682194194 = 1 ∧ iter 163 5127139747745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569682194194 ↔ P 5127139747745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 121, value 1010. -/
theorem cell17_meet : iter 121 569682194194 = iter 121 5127139747745 := by
  decide +kernel
/-- Cell 18 at j = 3772: u = 93347 + 3772*524288 = 1977707683, B = 1139159625490, arrivals 167/137. -/
theorem cell18_arrivals :
    iter 167 1139159625490 = 1 ∧ iter 137 10252436629409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139159625490 ↔ P 10252436629409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1139159625490 = iter 166 10252436629409 := by
  decide +kernel
/-- Cell 28 at j = 3772: u = 409824419 + 3772*452984832 = 1709068610723, B = 984423519776530, arrivals 367/389. -/
theorem cell28_arrivals :
    iter 367 984423519776530 = 1 ∧ iter 389 8859811677988769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984423519776530 ↔ P 8859811677988769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 388, value 2. -/
theorem cell28_meet : iter 388 984423519776530 = iter 388 8859811677988769 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3772: [0, 1, 2, 4, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4345426 ≠ iter k 39108833 ∧
    iter k 8691346 ≠ iter k 78222113 ∧
    iter k 17385490 ≠ iter k 156469409 ∧
    iter k 69536530 ≠ iter k 625828769 ∧
    iter k 2225205010 ≠ iter k 20026845089 ∧
    iter k 4449726226 ≠ iter k 40047536033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3772
