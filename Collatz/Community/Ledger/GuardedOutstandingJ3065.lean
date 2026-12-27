set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3065.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3065, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3065 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3065.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3065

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










/-- Cell 0 at j = 3065: u = 0 + 3065*2 = 6130, B = 3530962, arrivals 68/144. -/
theorem cell0_arrivals :
    iter 68 3530962 = 1 ∧ iter 144 31778657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3530962 ↔ P 31778657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3530962 = iter 143 31778657 := by
  decide +kernel
/-- Cell 1 at j = 3065: u = 1 + 3065*4 = 12261, B = 7062418, arrivals 107/102. -/
theorem cell1_arrivals :
    iter 107 7062418 = 1 ∧ iter 102 63561761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7062418 ↔ P 63561761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7062418 ≠ iter k 63561761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3065: u = 7 + 3065*8 = 24527, B = 14127634, arrivals 89/92. -/
theorem cell2_arrivals :
    iter 89 14127634 = 1 ∧ iter 92 127148705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14127634 ↔ P 127148705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14127634 ≠ iter k 127148705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3065: u = 11 + 3065*16 = 49051, B = 28253458, arrivals 101/166. -/
theorem cell3_arrivals :
    iter 101 28253458 = 1 ∧ iter 166 254281121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28253458 ↔ P 254281121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28253458 ≠ iter k 254281121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3065: u = 19 + 3065*32 = 98099, B = 56505106, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 56505106 = 1 ∧ iter 156 508545953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56505106 ↔ P 508545953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 38704979. -/
theorem cell4_meet : iter 37 56505106 = iter 37 508545953 := by
  decide +kernel
/-- Cell 5 at j = 3065: u = 3 + 3065*64 = 196163, B = 112989970, arrivals 187/149. -/
theorem cell5_arrivals :
    iter 187 112989970 = 1 ∧ iter 149 1016909729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112989970 ↔ P 1016909729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 112989970 = iter 186 1016909729 := by
  decide +kernel
/-- Cell 6 at j = 3065: u = 99 + 3065*128 = 392419, B = 226033426, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 226033426 = 1 ∧ iter 169 2034300833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226033426 ↔ P 2034300833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 25457474. -/
theorem cell6_meet : iter 19 226033426 = iter 19 2034300833 := by
  decide +kernel
/-- Cell 7 at j = 3065: u = 35 + 3065*256 = 784675, B = 451972882, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 451972882 = 1 ∧ iter 170 4067755937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451972882 ↔ P 4067755937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 67872485. -/
theorem cell7_meet : iter 17 451972882 = iter 17 4067755937 := by
  decide +kernel
/-- Cell 8 at j = 3065: u = 419 + 3065*512 = 1569699, B = 904146706, arrivals 133/152. -/
theorem cell8_arrivals :
    iter 133 904146706 = 1 ∧ iter 152 8137320353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904146706 ↔ P 8137320353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 904146706 ≠ iter k 8137320353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3065: u = 675 + 3065*1024 = 3139235, B = 1808199442, arrivals 134/99. -/
theorem cell9_arrivals :
    iter 134 1808199442 = 1 ∧ iter 99 16273794977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1808199442 ↔ P 16273794977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1808199442 ≠ iter k 16273794977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3065: u = 163 + 3065*2048 = 6277283, B = 3615715090, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 3615715090 = 1 ∧ iter 173 32541435809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3615715090 ↔ P 32541435809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 82, value 9092. -/
theorem cell10_meet : iter 82 3615715090 = iter 82 32541435809 := by
  decide +kernel
/-- Cell 11 at j = 3065: u = 1187 + 3065*4096 = 12555427, B = 7231926034, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 7231926034 = 1 ∧ iter 98 65087334305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7231926034 ↔ P 65087334305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 114540518. -/
theorem cell11_meet : iter 25 7231926034 = iter 25 65087334305 := by
  decide +kernel
/-- Cell 12 at j = 3065: u = 7331 + 3065*8192 = 25115811, B = 14466707218, arrivals 175/137. -/
theorem cell12_arrivals :
    iter 175 14466707218 = 1 ∧ iter 137 130200364961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14466707218 ↔ P 130200364961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 14466707218 = iter 174 130200364961 := by
  decide +kernel
/-- Cell 13 at j = 3065: u = 3235 + 3065*16384 = 50220195, B = 28926832402, arrivals 100/157. -/
theorem cell13_arrivals :
    iter 100 28926832402 = 1 ∧ iter 157 260341491617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28926832402 ↔ P 260341491617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28926832402 ≠ iter k 260341491617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3065: u = 11427 + 3065*32768 = 100445347, B = 57856519954, arrivals 204/185. -/
theorem cell14_arrivals :
    iter 204 57856519954 = 1 ∧ iter 185 520708679585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57856519954 ↔ P 520708679585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57856519954 ≠ iter k 520708679585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3065: u = 27811 + 3065*131072 = 401763491, B = 231415770898, arrivals 160/225. -/
theorem cell16_arrivals :
    iter 160 231415770898 = 1 ∧ iter 225 2082741938081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231415770898 ↔ P 2082741938081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231415770898 ≠ iter k 2082741938081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3065: u = 224419 + 3065*262144 = 803695779, B = 462928768786, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 462928768786 = 1 ∧ iter 215 4166358919073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462928768786 ↔ P 4166358919073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 4359593. -/
theorem cell17_meet : iter 69 462928768786 = iter 69 4166358919073 := by
  decide +kernel
/-- Cell 18 at j = 3065: u = 93347 + 3065*524288 = 1607036067, B = 925652774674, arrivals 162/216. -/
theorem cell18_arrivals :
    iter 162 925652774674 = 1 ∧ iter 216 8330874972065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925652774674 ↔ P 8330874972065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 925652774674 = iter 215 8330874972065 := by
  decide +kernel
/-- Cell 28 at j = 3065: u = 409824419 + 3065*452984832 = 1388808334499, B = 799953600671506, arrivals 148/175. -/
theorem cell28_arrivals :
    iter 148 799953600671506 = 1 ∧ iter 175 7199582406043553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799953600671506 ↔ P 7199582406043553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 799953600671506 ≠ iter k 7199582406043553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3065: [1, 2, 3, 8, 9, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7062418 ≠ iter k 63561761 ∧
    iter k 14127634 ≠ iter k 127148705 ∧
    iter k 28253458 ≠ iter k 254281121 ∧
    iter k 904146706 ≠ iter k 8137320353 ∧
    iter k 1808199442 ≠ iter k 16273794977 ∧
    iter k 28926832402 ≠ iter k 260341491617 ∧
    iter k 57856519954 ≠ iter k 520708679585 ∧
    iter k 231415770898 ≠ iter k 2082741938081 ∧
    iter k 799953600671506 ≠ iter k 7199582406043553 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3065
