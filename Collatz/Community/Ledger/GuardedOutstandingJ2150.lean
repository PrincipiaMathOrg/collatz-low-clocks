set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2150.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2150, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2150 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2150.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2150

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










/-- Cell 0 at j = 2150: u = 0 + 2150*2 = 4300, B = 2476882, arrivals 218/180. -/
theorem cell0_arrivals :
    iter 218 2476882 = 1 ∧ iter 180 22291937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2476882 ↔ P 22291937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 217, value 2. -/
theorem cell0_meet : iter 217 2476882 = iter 217 22291937 := by
  decide +kernel
/-- Cell 1 at j = 2150: u = 1 + 2150*4 = 8601, B = 4954258, arrivals 111/97. -/
theorem cell1_arrivals :
    iter 111 4954258 = 1 ∧ iter 97 44588321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4954258 ↔ P 44588321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 4954258 = iter 110 44588321 := by
  decide +kernel
/-- Cell 2 at j = 2150: u = 7 + 2150*8 = 17207, B = 9911314, arrivals 98/155. -/
theorem cell2_arrivals :
    iter 98 9911314 = 1 ∧ iter 155 89201825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9911314 ↔ P 89201825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9911314 ≠ iter k 89201825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2150: u = 11 + 2150*16 = 34411, B = 19820818, arrivals 99/286. -/
theorem cell3_arrivals :
    iter 99 19820818 = 1 ∧ iter 286 178387361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19820818 ↔ P 178387361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19820818 ≠ iter k 178387361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2150: u = 19 + 2150*32 = 68819, B = 39639826, arrivals 100/184. -/
theorem cell4_arrivals :
    iter 100 39639826 = 1 ∧ iter 184 356758433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39639826 ↔ P 356758433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 39639826 = iter 183 356758433 := by
  decide +kernel
/-- Cell 5 at j = 2150: u = 3 + 2150*64 = 137603, B = 79259410, arrivals 158/101. -/
theorem cell5_arrivals :
    iter 158 79259410 = 1 ∧ iter 101 713334689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79259410 ↔ P 713334689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79259410 ≠ iter k 713334689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2150: u = 99 + 2150*128 = 275299, B = 158572306, arrivals 113/148. -/
theorem cell6_arrivals :
    iter 113 158572306 = 1 ∧ iter 148 1427150753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158572306 ↔ P 1427150753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 158572306 ≠ iter k 1427150753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2150: u = 35 + 2150*256 = 550435, B = 317050642, arrivals 133/65. -/
theorem cell7_arrivals :
    iter 133 317050642 = 1 ∧ iter 65 2853455777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317050642 ↔ P 2853455777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 132, value 2. -/
theorem cell7_meet : iter 132 317050642 = iter 132 2853455777 := by
  decide +kernel
/-- Cell 8 at j = 2150: u = 419 + 2150*512 = 1101219, B = 634302226, arrivals 131/134. -/
theorem cell8_arrivals :
    iter 131 634302226 = 1 ∧ iter 134 5708720033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634302226 ↔ P 5708720033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 634302226 ≠ iter k 5708720033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2150: u = 675 + 2150*1024 = 2202275, B = 1268510482, arrivals 227/292. -/
theorem cell9_arrivals :
    iter 227 1268510482 = 1 ∧ iter 292 11416594337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1268510482 ↔ P 11416594337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1268510482 ≠ iter k 11416594337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2150: u = 163 + 2150*2048 = 4403363, B = 2536337170, arrivals 190/125. -/
theorem cell10_arrivals :
    iter 190 2536337170 = 1 ∧ iter 125 22827034529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2536337170 ↔ P 22827034529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2536337170 ≠ iter k 22827034529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2150: u = 1187 + 2150*4096 = 8807587, B = 5073170194, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 5073170194 = 1 ∧ iter 121 45658531745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5073170194 ↔ P 45658531745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 45196742. -/
theorem cell11_meet : iter 29 5073170194 = iter 29 45658531745 := by
  decide +kernel
/-- Cell 12 at j = 2150: u = 7331 + 2150*8192 = 17620131, B = 10149195538, arrivals 165/154. -/
theorem cell12_arrivals :
    iter 165 10149195538 = 1 ∧ iter 154 91342759841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10149195538 ↔ P 91342759841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10149195538 ≠ iter k 91342759841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2150: u = 3235 + 2150*16384 = 35228835, B = 20291809042, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 20291809042 = 1 ∧ iter 155 182626281377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20291809042 ↔ P 182626281377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 107, value 65450. -/
theorem cell13_meet : iter 107 20291809042 = iter 107 182626281377 := by
  decide +kernel
/-- Cell 14 at j = 2150: u = 11427 + 2150*32768 = 70462627, B = 40586473234, arrivals 194/110. -/
theorem cell14_arrivals :
    iter 194 40586473234 = 1 ∧ iter 110 365278259105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40586473234 ↔ P 365278259105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 40586473234 = iter 193 365278259105 := by
  decide +kernel
/-- Cell 16 at j = 2150: u = 27811 + 2150*131072 = 281832611, B = 162335584018, arrivals 142/112. -/
theorem cell16_arrivals :
    iter 142 162335584018 = 1 ∧ iter 112 1461020256161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162335584018 ↔ P 1461020256161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 162335584018 = iter 141 1461020256161 := by
  decide +kernel
/-- Cell 17 at j = 2150: u = 224419 + 2150*262144 = 563834019, B = 324768395026, arrivals 170/254. -/
theorem cell17_arrivals :
    iter 170 324768395026 = 1 ∧ iter 254 2922915555233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324768395026 ↔ P 2922915555233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 324768395026 = iter 253 2922915555233 := by
  decide +kernel
/-- Cell 18 at j = 2150: u = 93347 + 2150*524288 = 1127312547, B = 649332027154, arrivals 98/144. -/
theorem cell18_arrivals :
    iter 98 649332027154 = 1 ∧ iter 144 5843988244385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649332027154 ↔ P 5843988244385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 2. -/
theorem cell18_meet : iter 143 649332027154 = iter 143 5843988244385 := by
  decide +kernel
/-- Cell 28 at j = 2150: u = 409824419 + 2150*452984832 = 974327213219, B = 561212474814226, arrivals 119/241. -/
theorem cell28_arrivals :
    iter 119 561212474814226 = 1 ∧ iter 241 5050912273328033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561212474814226 ↔ P 5050912273328033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 561212474814226 = iter 240 5050912273328033 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2150: [2, 3, 5, 6, 8, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9911314 ≠ iter k 89201825 ∧
    iter k 19820818 ≠ iter k 178387361 ∧
    iter k 79259410 ≠ iter k 713334689 ∧
    iter k 158572306 ≠ iter k 1427150753 ∧
    iter k 634302226 ≠ iter k 5708720033 ∧
    iter k 1268510482 ≠ iter k 11416594337 ∧
    iter k 2536337170 ≠ iter k 22827034529 ∧
    iter k 10149195538 ≠ iter k 91342759841 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2150
