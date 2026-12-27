set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1660.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1660, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1660 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1660.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1660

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










/-- Cell 0 at j = 1660: u = 0 + 1660*2 = 3320, B = 1912402, arrivals 132/121. -/
theorem cell0_arrivals :
    iter 132 1912402 = 1 ∧ iter 121 17211617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1912402 ↔ P 17211617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1912402 ≠ iter k 17211617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1660: u = 1 + 1660*4 = 6641, B = 3825298, arrivals 122/133. -/
theorem cell1_arrivals :
    iter 122 3825298 = 1 ∧ iter 133 34427681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3825298 ↔ P 34427681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3825298 ≠ iter k 34427681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1660: u = 7 + 1660*8 = 13287, B = 7653394, arrivals 199/96. -/
theorem cell2_arrivals :
    iter 199 7653394 = 1 ∧ iter 96 68880545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7653394 ↔ P 68880545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7653394 ≠ iter k 68880545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1660: u = 11 + 1660*16 = 26571, B = 15304978, arrivals 162/124. -/
theorem cell3_arrivals :
    iter 162 15304978 = 1 ∧ iter 124 137744801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15304978 ↔ P 137744801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 15304978 = iter 161 137744801 := by
  decide +kernel
/-- Cell 4 at j = 1660: u = 19 + 1660*32 = 53139, B = 30608146, arrivals 144/155. -/
theorem cell4_arrivals :
    iter 144 30608146 = 1 ∧ iter 155 275473313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30608146 ↔ P 275473313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30608146 ≠ iter k 275473313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1660: u = 3 + 1660*64 = 106243, B = 61196050, arrivals 126/126. -/
theorem cell5_arrivals :
    iter 126 61196050 = 1 ∧ iter 126 550764449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61196050 ↔ P 550764449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 90, value 1316. -/
theorem cell5_meet : iter 90 61196050 = iter 90 550764449 := by
  decide +kernel
/-- Cell 6 at j = 1660: u = 99 + 1660*128 = 212579, B = 122445586, arrivals 65/127. -/
theorem cell6_arrivals :
    iter 65 122445586 = 1 ∧ iter 127 1102010273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122445586 ↔ P 1102010273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 122445586 = iter 126 1102010273 := by
  decide +kernel
/-- Cell 7 at j = 1660: u = 35 + 1660*256 = 424995, B = 244797202, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 244797202 = 1 ∧ iter 139 2203174817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244797202 ↔ P 2203174817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24507362. -/
theorem cell7_meet : iter 16 244797202 = iter 16 2203174817 := by
  decide +kernel
/-- Cell 8 at j = 1660: u = 419 + 1660*512 = 850339, B = 489795346, arrivals 213/213. -/
theorem cell8_arrivals :
    iter 213 489795346 = 1 ∧ iter 213 4408158113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489795346 ↔ P 4408158113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 829334. -/
theorem cell8_meet : iter 52 489795346 = iter 52 4408158113 := by
  decide +kernel
/-- Cell 9 at j = 1660: u = 675 + 1660*1024 = 1700515, B = 979496722, arrivals 130/141. -/
theorem cell9_arrivals :
    iter 130 979496722 = 1 ∧ iter 141 8815470497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979496722 ↔ P 8815470497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 979496722 ≠ iter k 8815470497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1660: u = 163 + 1660*2048 = 3399843, B = 1958309650, arrivals 169/150. -/
theorem cell10_arrivals :
    iter 169 1958309650 = 1 ∧ iter 150 17624786849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1958309650 ↔ P 17624786849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1958309650 ≠ iter k 17624786849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1660: u = 1187 + 1660*4096 = 6800547, B = 3917115154, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 3917115154 = 1 ∧ iter 116 35254036385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3917115154 ↔ P 35254036385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 2760446. -/
theorem cell11_meet : iter 39 3917115154 = iter 39 35254036385 := by
  decide +kernel
/-- Cell 12 at j = 1660: u = 7331 + 1660*8192 = 13606051, B = 7837085458, arrivals 209/179. -/
theorem cell12_arrivals :
    iter 209 7837085458 = 1 ∧ iter 179 70533769121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7837085458 ↔ P 70533769121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 7837085458 = iter 208 70533769121 := by
  decide +kernel
/-- Cell 13 at j = 1660: u = 3235 + 1660*16384 = 27200675, B = 15667588882, arrivals 172/153. -/
theorem cell13_arrivals :
    iter 172 15667588882 = 1 ∧ iter 153 141008299937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15667588882 ↔ P 141008299937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15667588882 ≠ iter k 141008299937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1660: u = 11427 + 1660*32768 = 54406307, B = 31338032914, arrivals 135/135. -/
theorem cell14_arrivals :
    iter 135 31338032914 = 1 ∧ iter 135 282042296225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31338032914 ↔ P 282042296225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 167702987. -/
theorem cell14_meet : iter 44 31338032914 = iter 44 282042296225 := by
  decide +kernel
/-- Cell 16 at j = 1660: u = 27811 + 1660*131072 = 217607331, B = 125341822738, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 125341822738 = 1 ∧ iter 156 1128076404641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125341822738 ↔ P 1128076404641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 628125212. -/
theorem cell16_meet : iter 33 125341822738 = iter 33 1128076404641 := by
  decide +kernel
/-- Cell 17 at j = 1660: u = 224419 + 1660*262144 = 435383459, B = 250780872466, arrivals 168/168. -/
theorem cell17_arrivals :
    iter 168 250780872466 = 1 ∧ iter 168 2257027852193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250780872466 ↔ P 2257027852193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 25191548. -/
theorem cell17_meet : iter 64 250780872466 = iter 64 2257027852193 := by
  decide +kernel
/-- Cell 18 at j = 1660: u = 93347 + 1660*524288 = 870411427, B = 501356982034, arrivals 177/261. -/
theorem cell18_arrivals :
    iter 177 501356982034 = 1 ∧ iter 261 4512212838305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501356982034 ↔ P 4512212838305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 260, value 2. -/
theorem cell18_meet : iter 260 501356982034 = iter 260 4512212838305 := by
  decide +kernel
/-- Cell 28 at j = 1660: u = 409824419 + 1660*452984832 = 752364645539, B = 433362035830546, arrivals 117/163. -/
theorem cell28_arrivals :
    iter 117 433362035830546 = 1 ∧ iter 163 3900258322474913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433362035830546 ↔ P 3900258322474913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 162, value 2. -/
theorem cell28_meet : iter 162 433362035830546 = iter 162 3900258322474913 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1660: [0, 1, 2, 4, 9, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1912402 ≠ iter k 17211617 ∧
    iter k 3825298 ≠ iter k 34427681 ∧
    iter k 7653394 ≠ iter k 68880545 ∧
    iter k 30608146 ≠ iter k 275473313 ∧
    iter k 979496722 ≠ iter k 8815470497 ∧
    iter k 1958309650 ≠ iter k 17624786849 ∧
    iter k 15667588882 ≠ iter k 141008299937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1660
