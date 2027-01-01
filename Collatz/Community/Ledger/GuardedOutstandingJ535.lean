set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 535.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 535, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 535 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 535.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ535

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










/-- Cell 0 at j = 535: u = 0 + 535*2 = 1070, B = 616402, arrivals 75/67. -/
theorem cell0_arrivals :
    iter 75 616402 = 1 ∧ iter 67 5547617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616402 ↔ P 5547617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 616402 = iter 74 5547617 := by
  decide +kernel
/-- Cell 1 at j = 535: u = 1 + 535*4 = 2141, B = 1233298, arrivals 41/95. -/
theorem cell1_arrivals :
    iter 41 1233298 = 1 ∧ iter 95 11099681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233298 ↔ P 11099681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 1233298 = iter 94 11099681 := by
  decide +kernel
/-- Cell 2 at j = 535: u = 7 + 535*8 = 4287, B = 2469394, arrivals 199/199. -/
theorem cell2_arrivals :
    iter 199 2469394 = 1 ∧ iter 199 22224545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2469394 ↔ P 22224545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 751781. -/
theorem cell2_meet : iter 35 2469394 = iter 35 22224545 := by
  decide +kernel
/-- Cell 3 at j = 535: u = 11 + 535*16 = 8571, B = 4936978, arrivals 116/135. -/
theorem cell3_arrivals :
    iter 116 4936978 = 1 ∧ iter 135 44432801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4936978 ↔ P 44432801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4936978 ≠ iter k 44432801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 535: u = 19 + 535*32 = 17139, B = 9872146, arrivals 98/79. -/
theorem cell4_arrivals :
    iter 98 9872146 = 1 ∧ iter 79 88849313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9872146 ↔ P 88849313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9872146 ≠ iter k 88849313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 535: u = 3 + 535*64 = 34243, B = 19724050, arrivals 202/72. -/
theorem cell5_arrivals :
    iter 202 19724050 = 1 ∧ iter 72 177516449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19724050 ↔ P 177516449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 201, value 2. -/
theorem cell5_meet : iter 201 19724050 = iter 201 177516449 := by
  decide +kernel
/-- Cell 6 at j = 535: u = 99 + 535*128 = 68579, B = 39501586, arrivals 249/114. -/
theorem cell6_arrivals :
    iter 249 39501586 = 1 ∧ iter 114 355514273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39501586 ↔ P 355514273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 39501586 ≠ iter k 355514273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 535: u = 35 + 535*256 = 136995, B = 78909202, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 78909202 = 1 ∧ iter 101 710182817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78909202 ↔ P 710182817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 50105. -/
theorem cell7_meet : iter 55 78909202 = iter 55 710182817 := by
  decide +kernel
/-- Cell 8 at j = 535: u = 419 + 535*512 = 274339, B = 158019346, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 158019346 = 1 ∧ iter 148 1422174113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158019346 ↔ P 1422174113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 1407791. -/
theorem cell8_meet : iter 29 158019346 = iter 29 1422174113 := by
  decide +kernel
/-- Cell 9 at j = 535: u = 675 + 535*1024 = 548515, B = 315944722, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 315944722 = 1 ∧ iter 117 2843502497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315944722 ↔ P 2843502497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 3017. -/
theorem cell9_meet : iter 88 315944722 = iter 88 2843502497 := by
  decide +kernel
/-- Cell 10 at j = 535: u = 163 + 535*2048 = 1095843, B = 631205650, arrivals 104/234. -/
theorem cell10_arrivals :
    iter 104 631205650 = 1 ∧ iter 234 5680850849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631205650 ↔ P 5680850849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 233, value 2. -/
theorem cell10_meet : iter 233 631205650 = iter 233 5680850849 := by
  decide +kernel
/-- Cell 11 at j = 535: u = 1187 + 535*4096 = 2192547, B = 1262907154, arrivals 116/170. -/
theorem cell11_arrivals :
    iter 116 1262907154 = 1 ∧ iter 170 11366164385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262907154 ↔ P 11366164385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 1262907154 = iter 169 11366164385 := by
  decide +kernel
/-- Cell 12 at j = 535: u = 7331 + 535*8192 = 4390051, B = 2528669458, arrivals 87/217. -/
theorem cell12_arrivals :
    iter 87 2528669458 = 1 ∧ iter 217 22758025121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2528669458 ↔ P 22758025121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 216, value 2. -/
theorem cell12_meet : iter 216 2528669458 = iter 216 22758025121 := by
  decide +kernel
/-- Cell 13 at j = 535: u = 3235 + 535*16384 = 8768675, B = 5050756882, arrivals 210/210. -/
theorem cell13_arrivals :
    iter 210 5050756882 = 1 ∧ iter 210 45456811937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5050756882 ↔ P 45456811937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 776. -/
theorem cell13_meet : iter 132 5050756882 = iter 132 45456811937 := by
  decide +kernel
/-- Cell 14 at j = 535: u = 11427 + 535*32768 = 17542307, B = 10104368914, arrivals 192/165. -/
theorem cell14_arrivals :
    iter 192 10104368914 = 1 ∧ iter 165 90939320225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10104368914 ↔ P 90939320225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10104368914 ≠ iter k 90939320225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 535: u = 27811 + 535*131072 = 70151331, B = 40407166738, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 40407166738 = 1 ∧ iter 175 363664500641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40407166738 ↔ P 363664500641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 16874363. -/
theorem cell16_meet : iter 35 40407166738 = iter 35 363664500641 := by
  decide +kernel
/-- Cell 17 at j = 535: u = 224419 + 535*262144 = 140471459, B = 80911560466, arrivals 111/130. -/
theorem cell17_arrivals :
    iter 111 80911560466 = 1 ∧ iter 130 728204044193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80911560466 ↔ P 728204044193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 80911560466 ≠ iter k 728204044193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 535: u = 93347 + 535*524288 = 280587427, B = 161618358034, arrivals 112/196. -/
theorem cell18_arrivals :
    iter 112 161618358034 = 1 ∧ iter 196 1454565222305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161618358034 ↔ P 1454565222305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 161618358034 = iter 195 1454565222305 := by
  decide +kernel
/-- Cell 28 at j = 535: u = 409824419 + 535*452984832 = 242756709539, B = 139827864694546, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 139827864694546 = 1 ∧ iter 220 1258450782250913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139827864694546 ↔ P 1258450782250913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 21897471305. -/
theorem cell28_meet : iter 38 139827864694546 = iter 38 1258450782250913 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 535: [3, 4, 6, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4936978 ≠ iter k 44432801 ∧
    iter k 9872146 ≠ iter k 88849313 ∧
    iter k 39501586 ≠ iter k 355514273 ∧
    iter k 10104368914 ≠ iter k 90939320225 ∧
    iter k 80911560466 ≠ iter k 728204044193 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ535
