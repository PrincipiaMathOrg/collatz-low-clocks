set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2603.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2603, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2603 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2603.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2603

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










/-- Cell 0 at j = 2603: u = 0 + 2603*2 = 5206, B = 2998738, arrivals 185/185. -/
theorem cell0_arrivals :
    iter 185 2998738 = 1 ∧ iter 185 26988641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2998738 ↔ P 26988641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 593588. -/
theorem cell0_meet : iter 80 2998738 = iter 80 26988641 := by
  decide +kernel
/-- Cell 1 at j = 2603: u = 1 + 2603*4 = 10413, B = 5997970, arrivals 94/205. -/
theorem cell1_arrivals :
    iter 94 5997970 = 1 ∧ iter 205 53981729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5997970 ↔ P 53981729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5997970 ≠ iter k 53981729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2603: u = 7 + 2603*8 = 20831, B = 11998738, arrivals 168/168. -/
theorem cell2_arrivals :
    iter 168 11998738 = 1 ∧ iter 168 107988641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11998738 ↔ P 107988641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 3260. -/
theorem cell2_meet : iter 80 11998738 = iter 80 107988641 := by
  decide +kernel
/-- Cell 3 at j = 2603: u = 11 + 2603*16 = 41659, B = 23995666, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 23995666 = 1 ∧ iter 150 215960993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23995666 ↔ P 215960993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 4328984. -/
theorem cell3_meet : iter 31 23995666 = iter 31 215960993 := by
  decide +kernel
/-- Cell 4 at j = 2603: u = 19 + 2603*32 = 83315, B = 47989522, arrivals 81/113. -/
theorem cell4_arrivals :
    iter 81 47989522 = 1 ∧ iter 113 431905697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47989522 ↔ P 431905697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 47989522 = iter 112 431905697 := by
  decide +kernel
/-- Cell 5 at j = 2603: u = 3 + 2603*64 = 166595, B = 95958802, arrivals 152/114. -/
theorem cell5_arrivals :
    iter 152 95958802 = 1 ∧ iter 114 863629217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95958802 ↔ P 863629217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 95958802 = iter 151 863629217 := by
  decide +kernel
/-- Cell 6 at j = 2603: u = 99 + 2603*128 = 333283, B = 191971090, arrivals 115/153. -/
theorem cell6_arrivals :
    iter 115 191971090 = 1 ∧ iter 153 1727739809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191971090 ↔ P 1727739809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 152, value 2. -/
theorem cell6_meet : iter 152 191971090 = iter 152 1727739809 := by
  decide +kernel
/-- Cell 7 at j = 2603: u = 35 + 2603*256 = 666403, B = 383848210, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 383848210 = 1 ∧ iter 154 3454633889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383848210 ↔ P 3454633889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 194542580. -/
theorem cell7_meet : iter 20 383848210 = iter 20 3454633889 := by
  decide +kernel
/-- Cell 8 at j = 2603: u = 419 + 2603*512 = 1333155, B = 767897362, arrivals 155/174. -/
theorem cell8_arrivals :
    iter 155 767897362 = 1 ∧ iter 174 6911076257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767897362 ↔ P 6911076257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 767897362 ≠ iter k 6911076257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2603: u = 675 + 2603*1024 = 2666147, B = 1535700754, arrivals 121/102. -/
theorem cell9_arrivals :
    iter 121 1535700754 = 1 ∧ iter 102 13821306785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1535700754 ↔ P 13821306785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1535700754 ≠ iter k 13821306785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2603: u = 163 + 2603*2048 = 5331107, B = 3070717714, arrivals 119/187. -/
theorem cell10_arrivals :
    iter 119 3070717714 = 1 ∧ iter 187 27636459425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3070717714 ↔ P 27636459425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 3070717714 = iter 186 27636459425 := by
  decide +kernel
/-- Cell 11 at j = 2603: u = 1187 + 2603*4096 = 10663075, B = 6141931282, arrivals 88/196. -/
theorem cell11_arrivals :
    iter 88 6141931282 = 1 ∧ iter 196 55277381537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6141931282 ↔ P 55277381537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 6141931282 = iter 195 55277381537 := by
  decide +kernel
/-- Cell 12 at j = 2603: u = 7331 + 2603*8192 = 21331107, B = 12286717714, arrivals 178/178. -/
theorem cell12_arrivals :
    iter 178 12286717714 = 1 ∧ iter 178 110580459425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12286717714 ↔ P 110580459425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 46, value 5479283. -/
theorem cell12_meet : iter 46 12286717714 = iter 46 110580459425 := by
  decide +kernel
/-- Cell 13 at j = 2603: u = 3235 + 2603*16384 = 42650787, B = 24566853394, arrivals 90/160. -/
theorem cell13_arrivals :
    iter 90 24566853394 = 1 ∧ iter 160 221101680545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24566853394 ↔ P 221101680545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 24566853394 = iter 159 221101680545 := by
  decide +kernel
/-- Cell 14 at j = 2603: u = 11427 + 2603*32768 = 85306531, B = 49136561938, arrivals 126/123. -/
theorem cell14_arrivals :
    iter 126 49136561938 = 1 ∧ iter 123 442229057441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49136561938 ↔ P 442229057441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49136561938 ≠ iter k 442229057441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2603: u = 27811 + 2603*131072 = 341208227, B = 196535938834, arrivals 182/128. -/
theorem cell16_arrivals :
    iter 182 196535938834 = 1 ∧ iter 128 1768823449505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196535938834 ↔ P 1768823449505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 196535938834 = iter 181 1768823449505 := by
  decide +kernel
/-- Cell 17 at j = 2603: u = 224419 + 2603*262144 = 682585251, B = 393169104658, arrivals 129/286. -/
theorem cell17_arrivals :
    iter 129 393169104658 = 1 ∧ iter 286 3538521941921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393169104658 ↔ P 3538521941921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 393169104658 ≠ iter k 3538521941921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2603: u = 93347 + 2603*524288 = 1364815011, B = 786133446418, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 786133446418 = 1 ∧ iter 184 7075201017761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786133446418 ↔ P 7075201017761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 16490. -/
theorem cell18_meet : iter 100 786133446418 = iter 100 7075201017761 := by
  decide +kernel
/-- Cell 28 at j = 2603: u = 409824419 + 2603*452984832 = 1179529342115, B = 679408901058322, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 679408901058322 = 1 ∧ iter 189 6114680109524897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679408901058322 ↔ P 6114680109524897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 94, value 8208298154. -/
theorem cell28_meet : iter 94 679408901058322 = iter 94 6114680109524897 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2603: [1, 8, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5997970 ≠ iter k 53981729 ∧
    iter k 767897362 ≠ iter k 6911076257 ∧
    iter k 1535700754 ≠ iter k 13821306785 ∧
    iter k 49136561938 ≠ iter k 442229057441 ∧
    iter k 393169104658 ≠ iter k 3538521941921 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2603
