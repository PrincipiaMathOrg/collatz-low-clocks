set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 478.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 478, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 478 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 478.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ478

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










/-- Cell 0 at j = 478: u = 0 + 478*2 = 956, B = 550738, arrivals 59/59. -/
theorem cell0_arrivals :
    iter 59 550738 = 1 ∧ iter 59 4956641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550738 ↔ P 4956641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 173. -/
theorem cell0_meet : iter 37 550738 = iter 37 4956641 := by
  decide +kernel
/-- Cell 1 at j = 478: u = 1 + 478*4 = 1913, B = 1101970, arrivals 98/144. -/
theorem cell1_arrivals :
    iter 98 1101970 = 1 ∧ iter 144 9917729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101970 ↔ P 9917729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 1101970 = iter 143 9917729 := by
  decide +kernel
/-- Cell 2 at j = 478: u = 7 + 478*8 = 3831, B = 2206738, arrivals 126/286. -/
theorem cell2_arrivals :
    iter 126 2206738 = 1 ∧ iter 286 19860641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2206738 ↔ P 19860641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 285, value 2. -/
theorem cell2_meet : iter 285 2206738 = iter 285 19860641 := by
  decide +kernel
/-- Cell 3 at j = 478: u = 11 + 478*16 = 7659, B = 4411666, arrivals 65/138. -/
theorem cell3_arrivals :
    iter 65 4411666 = 1 ∧ iter 138 39704993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4411666 ↔ P 39704993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4411666 ≠ iter k 39704993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 478: u = 19 + 478*32 = 15315, B = 8821522, arrivals 101/63. -/
theorem cell4_arrivals :
    iter 101 8821522 = 1 ∧ iter 63 79393697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8821522 ↔ P 79393697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 100, value 2. -/
theorem cell4_meet : iter 100 8821522 = iter 100 79393697 := by
  decide +kernel
/-- Cell 5 at j = 478: u = 3 + 478*64 = 30595, B = 17622802, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 17622802 = 1 ∧ iter 140 158605217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17622802 ↔ P 158605217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 744302. -/
theorem cell5_meet : iter 22 17622802 = iter 22 158605217 := by
  decide +kernel
/-- Cell 6 at j = 478: u = 99 + 478*128 = 61283, B = 35299090, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 35299090 = 1 ∧ iter 179 317691809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35299090 ↔ P 317691809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 323129. -/
theorem cell6_meet : iter 67 35299090 = iter 67 317691809 := by
  decide +kernel
/-- Cell 7 at j = 478: u = 35 + 478*256 = 122403, B = 70504210, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 70504210 = 1 ∧ iter 142 634537889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70504210 ↔ P 634537889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 125. -/
theorem cell7_meet : iter 73 70504210 = iter 73 634537889 := by
  decide +kernel
/-- Cell 8 at j = 478: u = 419 + 478*512 = 245155, B = 141209362, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 141209362 = 1 ∧ iter 105 1270884257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141209362 ↔ P 1270884257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 15903992. -/
theorem cell8_meet : iter 19 141209362 = iter 19 1270884257 := by
  decide +kernel
/-- Cell 9 at j = 478: u = 675 + 478*1024 = 490147, B = 282324754, arrivals 106/209. -/
theorem cell9_arrivals :
    iter 106 282324754 = 1 ∧ iter 209 2540922785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282324754 ↔ P 2540922785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 282324754 ≠ iter k 2540922785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 478: u = 163 + 478*2048 = 979107, B = 563965714, arrivals 153/191. -/
theorem cell10_arrivals :
    iter 153 563965714 = 1 ∧ iter 191 5075691425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563965714 ↔ P 5075691425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 563965714 = iter 190 5075691425 := by
  decide +kernel
/-- Cell 11 at j = 478: u = 1187 + 478*4096 = 1959075, B = 1128427282, arrivals 138/108. -/
theorem cell11_arrivals :
    iter 138 1128427282 = 1 ∧ iter 108 10155845537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128427282 ↔ P 10155845537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 1128427282 = iter 137 10155845537 := by
  decide +kernel
/-- Cell 12 at j = 478: u = 7331 + 478*8192 = 3923107, B = 2259709714, arrivals 136/136. -/
theorem cell12_arrivals :
    iter 136 2259709714 = 1 ∧ iter 136 20337387425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2259709714 ↔ P 20337387425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 77, value 6734. -/
theorem cell12_meet : iter 77 2259709714 = iter 77 20337387425 := by
  decide +kernel
/-- Cell 13 at j = 478: u = 3235 + 478*16384 = 7834787, B = 4512837394, arrivals 167/213. -/
theorem cell13_arrivals :
    iter 167 4512837394 = 1 ∧ iter 213 40615536545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4512837394 ↔ P 40615536545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 4512837394 = iter 212 40615536545 := by
  decide +kernel
/-- Cell 14 at j = 478: u = 11427 + 478*32768 = 15674531, B = 9028529938, arrivals 222/111. -/
theorem cell14_arrivals :
    iter 222 9028529938 = 1 ∧ iter 111 81256769441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9028529938 ↔ P 81256769441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9028529938 ≠ iter k 81256769441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 478: u = 27811 + 478*131072 = 62680227, B = 36103810834, arrivals 216/216. -/
theorem cell16_arrivals :
    iter 216 36103810834 = 1 ∧ iter 216 324934297505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36103810834 ↔ P 324934297505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 906680. -/
theorem cell16_meet : iter 66 36103810834 = iter 66 324934297505 := by
  decide +kernel
/-- Cell 17 at j = 478: u = 224419 + 478*262144 = 125529251, B = 72304848658, arrivals 133/209. -/
theorem cell17_arrivals :
    iter 133 72304848658 = 1 ∧ iter 209 650743637921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72304848658 ↔ P 650743637921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 72304848658 = iter 208 650743637921 := by
  decide +kernel
/-- Cell 18 at j = 478: u = 93347 + 478*524288 = 250703011, B = 144404934418, arrivals 199/283. -/
theorem cell18_arrivals :
    iter 199 144404934418 = 1 ∧ iter 283 1299644409761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144404934418 ↔ P 1299644409761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 282, value 2. -/
theorem cell18_meet : iter 282 144404934418 = iter 282 1299644409761 := by
  decide +kernel
/-- Cell 28 at j = 478: u = 409824419 + 478*452984832 = 216936574115, B = 124955466690322, arrivals 150/315. -/
theorem cell28_arrivals :
    iter 150 124955466690322 = 1 ∧ iter 315 1124599200212897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124955466690322 ↔ P 1124599200212897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 124955466690322 ≠ iter k 1124599200212897 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 478: [3, 9, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4411666 ≠ iter k 39704993 ∧
    iter k 282324754 ≠ iter k 2540922785 ∧
    iter k 9028529938 ≠ iter k 81256769441 ∧
    iter k 124955466690322 ≠ iter k 1124599200212897 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ478
