set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2330.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2330, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2330 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2330.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2330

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










/-- Cell 0 at j = 2330: u = 0 + 2330*2 = 4660, B = 2684242, arrivals 180/112. -/
theorem cell0_arrivals :
    iter 180 2684242 = 1 ∧ iter 112 24158177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2684242 ↔ P 24158177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 2684242 = iter 179 24158177 := by
  decide +kernel
/-- Cell 1 at j = 2330: u = 1 + 2330*4 = 9321, B = 5368978, arrivals 70/124. -/
theorem cell1_arrivals :
    iter 70 5368978 = 1 ∧ iter 124 48320801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5368978 ↔ P 48320801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5368978 = iter 123 48320801 := by
  decide +kernel
/-- Cell 2 at j = 2330: u = 7 + 2330*8 = 18647, B = 10740754, arrivals 68/144. -/
theorem cell2_arrivals :
    iter 68 10740754 = 1 ∧ iter 144 96666785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10740754 ↔ P 96666785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10740754 = iter 143 96666785 := by
  decide +kernel
/-- Cell 3 at j = 2330: u = 11 + 2330*16 = 37291, B = 21479698, arrivals 72/72. -/
theorem cell3_arrivals :
    iter 72 21479698 = 1 ∧ iter 72 193317281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21479698 ↔ P 193317281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 861131. -/
theorem cell3_meet : iter 30 21479698 = iter 30 193317281 := by
  decide +kernel
/-- Cell 4 at j = 2330: u = 19 + 2330*32 = 74579, B = 42957586, arrivals 73/135. -/
theorem cell4_arrivals :
    iter 73 42957586 = 1 ∧ iter 135 386618273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42957586 ↔ P 386618273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 42957586 = iter 134 386618273 := by
  decide +kernel
/-- Cell 5 at j = 2330: u = 3 + 2330*64 = 149123, B = 85894930, arrivals 182/174. -/
theorem cell5_arrivals :
    iter 182 85894930 = 1 ∧ iter 174 773054369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85894930 ↔ P 773054369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 85894930 = iter 181 773054369 := by
  decide +kernel
/-- Cell 6 at j = 2330: u = 99 + 2330*128 = 298339, B = 171843346, arrivals 137/110. -/
theorem cell6_arrivals :
    iter 137 171843346 = 1 ∧ iter 110 1546590113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171843346 ↔ P 1546590113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 171843346 ≠ iter k 1546590113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2330: u = 35 + 2330*256 = 596515, B = 343592722, arrivals 103/149. -/
theorem cell7_arrivals :
    iter 103 343592722 = 1 ∧ iter 149 3092334497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343592722 ↔ P 3092334497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 343592722 = iter 148 3092334497 := by
  decide +kernel
/-- Cell 8 at j = 2330: u = 419 + 2330*512 = 1193379, B = 687386386, arrivals 139/112. -/
theorem cell8_arrivals :
    iter 139 687386386 = 1 ∧ iter 112 6186477473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687386386 ↔ P 6186477473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 687386386 ≠ iter k 6186477473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2330: u = 675 + 2330*1024 = 2386595, B = 1374678802, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1374678802 = 1 ∧ iter 113 12372109217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1374678802 ↔ P 12372109217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 17437592. -/
theorem cell9_meet : iter 38 1374678802 = iter 38 12372109217 := by
  decide +kernel
/-- Cell 10 at j = 2330: u = 163 + 2330*2048 = 4772003, B = 2748673810, arrivals 125/187. -/
theorem cell10_arrivals :
    iter 125 2748673810 = 1 ∧ iter 187 24738064289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2748673810 ↔ P 24738064289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2748673810 = iter 186 24738064289 := by
  decide +kernel
/-- Cell 11 at j = 2330: u = 1187 + 2330*4096 = 9544867, B = 5497843474, arrivals 153/180. -/
theorem cell11_arrivals :
    iter 153 5497843474 = 1 ∧ iter 180 49480591265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5497843474 ↔ P 49480591265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5497843474 ≠ iter k 49480591265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2330: u = 7331 + 2330*8192 = 19094691, B = 10998542098, arrivals 135/154. -/
theorem cell12_arrivals :
    iter 135 10998542098 = 1 ∧ iter 154 98986878881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10998542098 ↔ P 98986878881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10998542098 ≠ iter k 98986878881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2330: u = 3235 + 2330*16384 = 38177955, B = 21990502162, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 21990502162 = 1 ∧ iter 182 197914519457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21990502162 ↔ P 197914519457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 10472294. -/
theorem cell13_meet : iter 57 21990502162 = iter 57 197914519457 := by
  decide +kernel
/-- Cell 14 at j = 2330: u = 11427 + 2330*32768 = 76360867, B = 43983859474, arrivals 126/156. -/
theorem cell14_arrivals :
    iter 126 43983859474 = 1 ∧ iter 156 395854735265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43983859474 ↔ P 395854735265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 43983859474 = iter 155 395854735265 := by
  decide +kernel
/-- Cell 16 at j = 2330: u = 27811 + 2330*131072 = 305425571, B = 175925128978, arrivals 112/250. -/
theorem cell16_arrivals :
    iter 112 175925128978 = 1 ∧ iter 250 1583326160801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175925128978 ↔ P 1583326160801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 249, value 2. -/
theorem cell16_meet : iter 249 175925128978 = iter 249 1583326160801 := by
  decide +kernel
/-- Cell 17 at j = 2330: u = 224419 + 2330*262144 = 611019939, B = 351947484946, arrivals 159/121. -/
theorem cell17_arrivals :
    iter 159 351947484946 = 1 ∧ iter 121 3167527364513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351947484946 ↔ P 3167527364513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 351947484946 = iter 158 3167527364513 := by
  decide +kernel
/-- Cell 18 at j = 2330: u = 93347 + 2330*524288 = 1221684387, B = 703690206994, arrivals 206/179. -/
theorem cell18_arrivals :
    iter 206 703690206994 = 1 ∧ iter 179 6333211862945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703690206994 ↔ P 6333211862945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 703690206994 ≠ iter k 6333211862945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2330: u = 409824419 + 2330*452984832 = 1055864482979, B = 608177942195986, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 608177942195986 = 1 ∧ iter 230 5473601479763873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608177942195986 ↔ P 5473601479763873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 848513189. -/
theorem cell28_meet : iter 67 608177942195986 = iter 67 5473601479763873 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2330: [6, 8, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 171843346 ≠ iter k 1546590113 ∧
    iter k 687386386 ≠ iter k 6186477473 ∧
    iter k 5497843474 ≠ iter k 49480591265 ∧
    iter k 10998542098 ≠ iter k 98986878881 ∧
    iter k 703690206994 ≠ iter k 6333211862945 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2330
