set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3711.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3711, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3711 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3711.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3711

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










/-- Cell 0 at j = 3711: u = 0 + 3711*2 = 7422, B = 4275154, arrivals 84/184. -/
theorem cell0_arrivals :
    iter 84 4275154 = 1 ∧ iter 184 38476385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4275154 ↔ P 38476385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4275154 = iter 183 38476385 := by
  decide +kernel
/-- Cell 1 at j = 3711: u = 1 + 3711*4 = 14845, B = 8550802, arrivals 101/85. -/
theorem cell1_arrivals :
    iter 101 8550802 = 1 ∧ iter 85 76957217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8550802 ↔ P 76957217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 8550802 = iter 100 76957217 := by
  decide +kernel
/-- Cell 2 at j = 3711: u = 7 + 3711*8 = 29695, B = 17104402, arrivals 102/170. -/
theorem cell2_arrivals :
    iter 102 17104402 = 1 ∧ iter 170 153939617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17104402 ↔ P 153939617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 17104402 = iter 169 153939617 := by
  decide +kernel
/-- Cell 3 at j = 3711: u = 11 + 3711*16 = 59387, B = 34206994, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 34206994 = 1 ∧ iter 160 307862945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34206994 ↔ P 307862945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 128567. -/
theorem cell3_meet : iter 35 34206994 = iter 35 307862945 := by
  decide +kernel
/-- Cell 4 at j = 3711: u = 19 + 3711*32 = 118771, B = 68412178, arrivals 161/104. -/
theorem cell4_arrivals :
    iter 161 68412178 = 1 ∧ iter 104 615709601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68412178 ↔ P 615709601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68412178 ≠ iter k 615709601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3711: u = 3 + 3711*64 = 237507, B = 136804114, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 136804114 = 1 ∧ iter 162 1231237025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136804114 ↔ P 1231237025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 92765. -/
theorem cell5_meet : iter 66 136804114 = iter 66 1231237025 := by
  decide +kernel
/-- Cell 6 at j = 3711: u = 99 + 3711*128 = 475107, B = 273661714, arrivals 63/106. -/
theorem cell6_arrivals :
    iter 63 273661714 = 1 ∧ iter 106 2462955425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273661714 ↔ P 2462955425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 273661714 ≠ iter k 2462955425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3711: u = 35 + 3711*256 = 950051, B = 547229458, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 547229458 = 1 ∧ iter 191 4925065121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547229458 ↔ P 4925065121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 123265658. -/
theorem cell7_meet : iter 18 547229458 = iter 18 4925065121 := by
  decide +kernel
/-- Cell 8 at j = 3711: u = 419 + 3711*512 = 1900451, B = 1094659858, arrivals 165/146. -/
theorem cell8_arrivals :
    iter 165 1094659858 = 1 ∧ iter 146 9851938721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094659858 ↔ P 9851938721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1094659858 ≠ iter k 9851938721 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3711: u = 675 + 3711*1024 = 3800739, B = 2189225746, arrivals 193/131. -/
theorem cell9_arrivals :
    iter 193 2189225746 = 1 ∧ iter 131 19703031713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2189225746 ↔ P 19703031713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2189225746 = iter 192 19703031713 := by
  decide +kernel
/-- Cell 10 at j = 3711: u = 163 + 3711*2048 = 7600291, B = 4377767698, arrivals 251/251. -/
theorem cell10_arrivals :
    iter 251 4377767698 = 1 ∧ iter 251 39399909281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4377767698 ↔ P 39399909281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 1252280. -/
theorem cell10_meet : iter 72 4377767698 = iter 72 39399909281 := by
  decide +kernel
/-- Cell 11 at j = 3711: u = 1187 + 3711*4096 = 15201443, B = 8756031250, arrivals 95/187. -/
theorem cell11_arrivals :
    iter 95 8756031250 = 1 ∧ iter 187 78804281249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8756031250 ↔ P 78804281249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8756031250 = iter 186 78804281249 := by
  decide +kernel
/-- Cell 12 at j = 3711: u = 7331 + 3711*8192 = 30407843, B = 17514917650, arrivals 80/161. -/
theorem cell12_arrivals :
    iter 80 17514917650 = 1 ∧ iter 161 157634258849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17514917650 ↔ P 157634258849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17514917650 ≠ iter k 157634258849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3711: u = 3235 + 3711*16384 = 60804259, B = 35023253266, arrivals 97/197. -/
theorem cell13_arrivals :
    iter 97 35023253266 = 1 ∧ iter 197 315209279393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35023253266 ↔ P 315209279393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 35023253266 = iter 196 315209279393 := by
  decide +kernel
/-- Cell 14 at j = 3711: u = 11427 + 3711*32768 = 121613475, B = 70049361682, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 70049361682 = 1 ∧ iter 209 630444255137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70049361682 ↔ P 630444255137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 445790. -/
theorem cell14_meet : iter 87 70049361682 = iter 87 630444255137 := by
  decide +kernel
/-- Cell 16 at j = 3711: u = 27811 + 3711*131072 = 486436003, B = 280187137810, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 280187137810 = 1 ∧ iter 200 2521684240289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280187137810 ↔ P 2521684240289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 1172729. -/
theorem cell16_meet : iter 67 280187137810 = iter 67 2521684240289 := by
  decide +kernel
/-- Cell 17 at j = 3711: u = 224419 + 3711*262144 = 973040803, B = 560471502610, arrivals 239/185. -/
theorem cell17_arrivals :
    iter 239 560471502610 = 1 ∧ iter 185 5044243523489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560471502610 ↔ P 5044243523489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 560471502610 = iter 238 5044243523489 := by
  decide +kernel
/-- Cell 18 at j = 3711: u = 93347 + 3711*524288 = 1945726115, B = 1120738242322, arrivals 202/224. -/
theorem cell18_arrivals :
    iter 202 1120738242322 = 1 ∧ iter 224 10086644180897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120738242322 ↔ P 10086644180897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1120738242322 = iter 223 10086644180897 := by
  decide +kernel
/-- Cell 28 at j = 3711: u = 409824419 + 3711*452984832 = 1681436535971, B = 968507444719378, arrivals 348/348. -/
theorem cell28_arrivals :
    iter 348 968507444719378 = 1 ∧ iter 348 8716567002474401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968507444719378 ↔ P 8716567002474401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 42657532940. -/
theorem cell28_meet : iter 43 968507444719378 = iter 43 8716567002474401 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3711: [4, 6, 8, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 68412178 ≠ iter k 615709601 ∧
    iter k 273661714 ≠ iter k 2462955425 ∧
    iter k 1094659858 ≠ iter k 9851938721 ∧
    iter k 17514917650 ≠ iter k 157634258849 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3711
