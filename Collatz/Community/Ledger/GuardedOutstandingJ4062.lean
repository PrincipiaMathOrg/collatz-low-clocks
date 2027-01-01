set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4062.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4062, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4062 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4062.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4062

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










/-- Cell 0 at j = 4062: u = 0 + 4062*2 = 8124, B = 4679506, arrivals 257/257. -/
theorem cell0_arrivals :
    iter 257 4679506 = 1 ∧ iter 257 42115553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4679506 ↔ P 42115553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 702719. -/
theorem cell0_meet : iter 17 4679506 = iter 17 42115553 := by
  decide +kernel
/-- Cell 1 at j = 4062: u = 1 + 4062*4 = 16249, B = 9359506, arrivals 220/136. -/
theorem cell1_arrivals :
    iter 220 9359506 = 1 ∧ iter 136 84235553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9359506 ↔ P 84235553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 219, value 2. -/
theorem cell1_meet : iter 219 9359506 = iter 219 84235553 := by
  decide +kernel
/-- Cell 2 at j = 4062: u = 7 + 4062*8 = 32503, B = 18721810, arrivals 94/159. -/
theorem cell2_arrivals :
    iter 94 18721810 = 1 ∧ iter 159 168496289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18721810 ↔ P 168496289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18721810 ≠ iter k 168496289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4062: u = 11 + 4062*16 = 65003, B = 37441810, arrivals 92/195. -/
theorem cell3_arrivals :
    iter 92 37441810 = 1 ∧ iter 195 336976289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37441810 ↔ P 336976289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37441810 ≠ iter k 336976289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4062: u = 19 + 4062*32 = 130003, B = 74881810, arrivals 107/123. -/
theorem cell4_arrivals :
    iter 107 74881810 = 1 ∧ iter 123 673936289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74881810 ↔ P 673936289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 74881810 = iter 122 673936289 := by
  decide +kernel
/-- Cell 5 at j = 4062: u = 3 + 4062*64 = 259971, B = 149743378, arrivals 262/67. -/
theorem cell5_arrivals :
    iter 262 149743378 = 1 ∧ iter 67 1347690401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149743378 ↔ P 1347690401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149743378 ≠ iter k 1347690401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4062: u = 99 + 4062*128 = 520035, B = 299540242, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 299540242 = 1 ∧ iter 125 2695862177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299540242 ↔ P 2695862177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 300557. -/
theorem cell6_meet : iter 48 299540242 = iter 48 2695862177 := by
  decide +kernel
/-- Cell 7 at j = 4062: u = 35 + 4062*256 = 1039907, B = 598986514, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 598986514 = 1 ∧ iter 126 5390878625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598986514 ↔ P 5390878625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 97, value 911. -/
theorem cell7_meet : iter 97 598986514 = iter 97 5390878625 := by
  decide +kernel
/-- Cell 8 at j = 4062: u = 419 + 4062*512 = 2080163, B = 1198173970, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1198173970 = 1 ∧ iter 165 10783565729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198173970 ↔ P 10783565729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 134946776. -/
theorem cell8_meet : iter 19 1198173970 = iter 19 10783565729 := by
  decide +kernel
/-- Cell 9 at j = 4062: u = 675 + 4062*1024 = 4160163, B = 2396253970, arrivals 101/144. -/
theorem cell9_arrivals :
    iter 101 2396253970 = 1 ∧ iter 144 21566285729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2396253970 ↔ P 21566285729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2396253970 ≠ iter k 21566285729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4062: u = 163 + 4062*2048 = 8319139, B = 4791824146, arrivals 167/229. -/
theorem cell10_arrivals :
    iter 167 4791824146 = 1 ∧ iter 229 43126417313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4791824146 ↔ P 43126417313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 228, value 2. -/
theorem cell10_meet : iter 228 4791824146 = iter 228 43126417313 := by
  decide +kernel
/-- Cell 11 at j = 4062: u = 1187 + 4062*4096 = 16639139, B = 9584144146, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 9584144146 = 1 ∧ iter 103 86257297313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9584144146 ↔ P 86257297313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 81048944. -/
theorem cell11_meet : iter 37 9584144146 = iter 37 86257297313 := by
  decide +kernel
/-- Cell 12 at j = 4062: u = 7331 + 4062*8192 = 33283235, B = 19171143442, arrivals 101/101. -/
theorem cell12_arrivals :
    iter 101 19171143442 = 1 ∧ iter 101 172540290977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19171143442 ↔ P 172540290977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 3206027. -/
theorem cell12_meet : iter 49 19171143442 = iter 49 172540290977 := by
  decide +kernel
/-- Cell 13 at j = 4062: u = 3235 + 4062*16384 = 66555043, B = 38335704850, arrivals 102/178. -/
theorem cell13_arrivals :
    iter 102 38335704850 = 1 ∧ iter 178 345021343649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38335704850 ↔ P 345021343649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 38335704850 = iter 177 345021343649 := by
  decide +kernel
/-- Cell 14 at j = 4062: u = 11427 + 4062*32768 = 133115043, B = 76674264850, arrivals 103/141. -/
theorem cell14_arrivals :
    iter 103 76674264850 = 1 ∧ iter 141 690068383649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76674264850 ↔ P 690068383649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 2. -/
theorem cell14_meet : iter 140 76674264850 = iter 140 690068383649 := by
  decide +kernel
/-- Cell 16 at j = 4062: u = 27811 + 4062*131072 = 532442275, B = 306686750482, arrivals 135/108. -/
theorem cell16_arrivals :
    iter 135 306686750482 = 1 ∧ iter 108 2760180754337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306686750482 ↔ P 2760180754337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 306686750482 ≠ iter k 2760180754337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4062: u = 224419 + 4062*262144 = 1065053347, B = 613470727954, arrivals 152/236. -/
theorem cell17_arrivals :
    iter 152 613470727954 = 1 ∧ iter 236 5521236551585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613470727954 ↔ P 5521236551585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 613470727954 = iter 235 5521236551585 := by
  decide +kernel
/-- Cell 18 at j = 4062: u = 93347 + 4062*524288 = 2129751203, B = 1226736693010, arrivals 175/237. -/
theorem cell18_arrivals :
    iter 175 1226736693010 = 1 ∧ iter 237 11040630237089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226736693010 ↔ P 11040630237089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 1226736693010 = iter 236 11040630237089 := by
  decide +kernel
/-- Cell 28 at j = 4062: u = 409824419 + 4062*452984832 = 1840434212003, B = 1060090106113810, arrivals 210/280. -/
theorem cell28_arrivals :
    iter 210 1060090106113810 = 1 ∧ iter 280 9540810955024289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060090106113810 ↔ P 9540810955024289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 1060090106113810 = iter 279 9540810955024289 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4062: [2, 3, 5, 9, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18721810 ≠ iter k 168496289 ∧
    iter k 37441810 ≠ iter k 336976289 ∧
    iter k 149743378 ≠ iter k 1347690401 ∧
    iter k 2396253970 ≠ iter k 21566285729 ∧
    iter k 306686750482 ≠ iter k 2760180754337 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4062
