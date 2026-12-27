set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 884.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 884, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 884 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 884.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ884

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










/-- Cell 0 at j = 884: u = 0 + 884*2 = 1768, B = 1018450, arrivals 74/90. -/
theorem cell0_arrivals :
    iter 74 1018450 = 1 ∧ iter 90 9166049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018450 ↔ P 9166049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 1018450 = iter 89 9166049 := by
  decide +kernel
/-- Cell 1 at j = 884: u = 1 + 884*4 = 3537, B = 2037394, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 2037394 = 1 ∧ iter 75 18336545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2037394 ↔ P 18336545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 48404. -/
theorem cell1_meet : iter 26 2037394 = iter 26 18336545 := by
  decide +kernel
/-- Cell 2 at j = 884: u = 7 + 884*8 = 7079, B = 4077586, arrivals 130/149. -/
theorem cell2_arrivals :
    iter 130 4077586 = 1 ∧ iter 149 36698273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4077586 ↔ P 36698273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4077586 ≠ iter k 36698273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 884: u = 11 + 884*16 = 14155, B = 8153362, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 8153362 = 1 ∧ iter 150 73380257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8153362 ↔ P 73380257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 26210. -/
theorem cell3_meet : iter 59 8153362 = iter 59 73380257 := by
  decide +kernel
/-- Cell 4 at j = 884: u = 19 + 884*32 = 28307, B = 16304914, arrivals 67/67. -/
theorem cell4_arrivals :
    iter 67 16304914 = 1 ∧ iter 67 146744225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16304914 ↔ P 146744225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 122564. -/
theorem cell4_meet : iter 34 16304914 = iter 34 146744225 := by
  decide +kernel
/-- Cell 5 at j = 884: u = 3 + 884*64 = 56579, B = 32589586, arrivals 198/79. -/
theorem cell5_arrivals :
    iter 198 32589586 = 1 ∧ iter 79 293306273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32589586 ↔ P 293306273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32589586 ≠ iter k 293306273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 884: u = 99 + 884*128 = 113251, B = 65232658, arrivals 80/99. -/
theorem cell6_arrivals :
    iter 80 65232658 = 1 ∧ iter 99 587093921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65232658 ↔ P 587093921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 65232658 ≠ iter k 587093921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 884: u = 35 + 884*256 = 226339, B = 130371346, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 130371346 = 1 ∧ iter 135 1173342113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130371346 ↔ P 1173342113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13051856. -/
theorem cell7_meet : iter 16 130371346 = iter 16 1173342113 := by
  decide +kernel
/-- Cell 8 at j = 884: u = 419 + 884*512 = 453027, B = 260943634, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 260943634 = 1 ∧ iter 101 2348492705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260943634 ↔ P 2348492705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 89, value 416. -/
theorem cell8_meet : iter 89 260943634 = iter 89 2348492705 := by
  decide +kernel
/-- Cell 9 at j = 884: u = 675 + 884*1024 = 905891, B = 521793298, arrivals 148/164. -/
theorem cell9_arrivals :
    iter 148 521793298 = 1 ∧ iter 164 4696139681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521793298 ↔ P 4696139681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 521793298 = iter 163 4696139681 := by
  decide +kernel
/-- Cell 10 at j = 884: u = 163 + 884*2048 = 1810595, B = 1042902802, arrivals 119/176. -/
theorem cell10_arrivals :
    iter 119 1042902802 = 1 ∧ iter 176 9386125217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042902802 ↔ P 9386125217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1042902802 ≠ iter k 9386125217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 884: u = 1187 + 884*4096 = 3622051, B = 2086301458, arrivals 215/215. -/
theorem cell11_arrivals :
    iter 215 2086301458 = 1 ∧ iter 215 18776713121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2086301458 ↔ P 18776713121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 22028807. -/
theorem cell11_meet : iter 24 2086301458 = iter 24 18776713121 := by
  decide +kernel
/-- Cell 12 at j = 884: u = 7331 + 884*8192 = 7249059, B = 4175458066, arrivals 70/159. -/
theorem cell12_arrivals :
    iter 70 4175458066 = 1 ∧ iter 159 37579122593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4175458066 ↔ P 37579122593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4175458066 ≠ iter k 37579122593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 884: u = 3235 + 884*16384 = 14486691, B = 8344334098, arrivals 160/206. -/
theorem cell13_arrivals :
    iter 160 8344334098 = 1 ∧ iter 206 75099006881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8344334098 ↔ P 75099006881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 8344334098 = iter 205 75099006881 := by
  decide +kernel
/-- Cell 14 at j = 884: u = 11427 + 884*32768 = 28978339, B = 16691523346, arrivals 142/199. -/
theorem cell14_arrivals :
    iter 142 16691523346 = 1 ∧ iter 199 150223710113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16691523346 ↔ P 150223710113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16691523346 ≠ iter k 150223710113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 884: u = 27811 + 884*131072 = 115895459, B = 66755784466, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 66755784466 = 1 ∧ iter 155 600802060193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66755784466 ↔ P 600802060193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 250899842. -/
theorem cell16_meet : iter 35 66755784466 = iter 35 600802060193 := by
  decide +kernel
/-- Cell 17 at j = 884: u = 224419 + 884*262144 = 231959715, B = 133608795922, arrivals 164/210. -/
theorem cell17_arrivals :
    iter 164 133608795922 = 1 ∧ iter 210 1202479163297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133608795922 ↔ P 1202479163297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 133608795922 = iter 209 1202479163297 := by
  decide +kernel
/-- Cell 18 at j = 884: u = 93347 + 884*524288 = 463563939, B = 267012828946, arrivals 108/127. -/
theorem cell18_arrivals :
    iter 108 267012828946 = 1 ∧ iter 127 2403115460513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267012828946 ↔ P 2403115460513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 267012828946 ≠ iter k 2403115460513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 884: u = 409824419 + 884*452984832 = 400848415907, B = 230888687562514, arrivals 330/178. -/
theorem cell28_arrivals :
    iter 330 230888687562514 = 1 ∧ iter 178 2077998188062625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230888687562514 ↔ P 2077998188062625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 329, value 2. -/
theorem cell28_meet : iter 329 230888687562514 = iter 329 2077998188062625 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 884: [2, 5, 6, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4077586 ≠ iter k 36698273 ∧
    iter k 32589586 ≠ iter k 293306273 ∧
    iter k 65232658 ≠ iter k 587093921 ∧
    iter k 1042902802 ≠ iter k 9386125217 ∧
    iter k 4175458066 ≠ iter k 37579122593 ∧
    iter k 16691523346 ≠ iter k 150223710113 ∧
    iter k 267012828946 ≠ iter k 2403115460513 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ884
