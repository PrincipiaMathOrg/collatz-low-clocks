set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3586.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3586, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3586 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3586.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3586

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










/-- Cell 0 at j = 3586: u = 0 + 3586*2 = 7172, B = 4131154, arrivals 73/114. -/
theorem cell0_arrivals :
    iter 73 4131154 = 1 ∧ iter 114 37180385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4131154 ↔ P 37180385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4131154 ≠ iter k 37180385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3586: u = 1 + 3586*4 = 14345, B = 8262802, arrivals 131/77. -/
theorem cell1_arrivals :
    iter 131 8262802 = 1 ∧ iter 77 74365217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8262802 ↔ P 74365217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8262802 = iter 130 74365217 := by
  decide +kernel
/-- Cell 2 at j = 3586: u = 7 + 3586*8 = 28695, B = 16528402, arrivals 75/178. -/
theorem cell2_arrivals :
    iter 75 16528402 = 1 ∧ iter 178 148755617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16528402 ↔ P 148755617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16528402 ≠ iter k 148755617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3586: u = 11 + 3586*16 = 57387, B = 33054994, arrivals 141/236. -/
theorem cell3_arrivals :
    iter 141 33054994 = 1 ∧ iter 236 297494945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33054994 ↔ P 297494945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33054994 ≠ iter k 297494945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3586: u = 19 + 3586*32 = 114771, B = 66108178, arrivals 115/180. -/
theorem cell4_arrivals :
    iter 115 66108178 = 1 ∧ iter 180 594973601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66108178 ↔ P 594973601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66108178 ≠ iter k 594973601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3586: u = 3 + 3586*64 = 229507, B = 132196114, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 132196114 = 1 ∧ iter 116 1189765025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132196114 ↔ P 1189765025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 5962268. -/
theorem cell5_meet : iter 33 132196114 = iter 33 1189765025 := by
  decide +kernel
/-- Cell 6 at j = 3586: u = 99 + 3586*128 = 459107, B = 264445714, arrivals 182/117. -/
theorem cell6_arrivals :
    iter 182 264445714 = 1 ∧ iter 117 2380011425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264445714 ↔ P 2380011425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 264445714 ≠ iter k 2380011425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3586: u = 35 + 3586*256 = 918051, B = 528797458, arrivals 183/72. -/
theorem cell7_arrivals :
    iter 183 528797458 = 1 ∧ iter 72 4759177121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528797458 ↔ P 4759177121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 528797458 ≠ iter k 4759177121 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3586: u = 419 + 3586*512 = 1836451, B = 1057795858, arrivals 168/119. -/
theorem cell8_arrivals :
    iter 168 1057795858 = 1 ∧ iter 119 9520162721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057795858 ↔ P 9520162721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1057795858 ≠ iter k 9520162721 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3586: u = 675 + 3586*1024 = 3672739, B = 2115497746, arrivals 242/196. -/
theorem cell9_arrivals :
    iter 242 2115497746 = 1 ∧ iter 196 19039479713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2115497746 ↔ P 19039479713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 2115497746 = iter 241 19039479713 := by
  decide +kernel
/-- Cell 10 at j = 3586: u = 163 + 3586*2048 = 7344291, B = 4230311698, arrivals 86/132. -/
theorem cell10_arrivals :
    iter 86 4230311698 = 1 ∧ iter 132 38072805281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4230311698 ↔ P 38072805281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4230311698 = iter 131 38072805281 := by
  decide +kernel
/-- Cell 11 at j = 3586: u = 1187 + 3586*4096 = 14689443, B = 8461119250, arrivals 103/206. -/
theorem cell11_arrivals :
    iter 103 8461119250 = 1 ∧ iter 206 76150073249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8461119250 ↔ P 76150073249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8461119250 ≠ iter k 76150073249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3586: u = 7331 + 3586*8192 = 29383843, B = 16925093650, arrivals 123/142. -/
theorem cell12_arrivals :
    iter 123 16925093650 = 1 ∧ iter 142 152325842849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16925093650 ↔ P 152325842849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16925093650 ≠ iter k 152325842849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3586: u = 3235 + 3586*16384 = 58756259, B = 33843605266, arrivals 227/200. -/
theorem cell13_arrivals :
    iter 227 33843605266 = 1 ∧ iter 200 304592447393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33843605266 ↔ P 304592447393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33843605266 ≠ iter k 304592447393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3586: u = 11427 + 3586*32768 = 117517475, B = 67690065682, arrivals 201/228. -/
theorem cell14_arrivals :
    iter 201 67690065682 = 1 ∧ iter 228 609210591137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67690065682 ↔ P 609210591137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67690065682 ≠ iter k 609210591137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3586: u = 27811 + 3586*131072 = 470052003, B = 270749953810, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 270749953810 = 1 ∧ iter 146 2436749584289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270749953810 ↔ P 2436749584289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 402017384. -/
theorem cell16_meet : iter 30 270749953810 = iter 30 2436749584289 := by
  decide +kernel
/-- Cell 17 at j = 3586: u = 224419 + 3586*262144 = 940272803, B = 541597134610, arrivals 120/193. -/
theorem cell17_arrivals :
    iter 120 541597134610 = 1 ∧ iter 193 4874374211489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541597134610 ↔ P 4874374211489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 541597134610 ≠ iter k 4874374211489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3586: u = 93347 + 3586*524288 = 1880190115, B = 1082989506322, arrivals 232/232. -/
theorem cell18_arrivals :
    iter 232 1082989506322 = 1 ∧ iter 232 9746905556897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082989506322 ↔ P 9746905556897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 20. -/
theorem cell18_meet : iter 226 1082989506322 = iter 226 9746905556897 := by
  decide +kernel
/-- Cell 28 at j = 3586: u = 409824419 + 3586*452984832 = 1624813431971, B = 935892536815378, arrivals 321/172. -/
theorem cell28_arrivals :
    iter 321 935892536815378 = 1 ∧ iter 172 8423032831338401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935892536815378 ↔ P 8423032831338401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 935892536815378 ≠ iter k 8423032831338401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 3586: [0, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4131154 ≠ iter k 37180385 ∧
    iter k 16528402 ≠ iter k 148755617 ∧
    iter k 33054994 ≠ iter k 297494945 ∧
    iter k 66108178 ≠ iter k 594973601 ∧
    iter k 264445714 ≠ iter k 2380011425 ∧
    iter k 528797458 ≠ iter k 4759177121 ∧
    iter k 1057795858 ≠ iter k 9520162721 ∧
    iter k 8461119250 ≠ iter k 76150073249 ∧
    iter k 16925093650 ≠ iter k 152325842849 ∧
    iter k 33843605266 ≠ iter k 304592447393 ∧
    iter k 67690065682 ≠ iter k 609210591137 ∧
    iter k 541597134610 ≠ iter k 4874374211489 ∧
    iter k 935892536815378 ≠ iter k 8423032831338401 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3586
