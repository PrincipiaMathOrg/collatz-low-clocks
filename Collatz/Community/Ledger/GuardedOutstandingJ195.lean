set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 195.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 195, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 195 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 195.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ195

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










/-- Cell 0 at j = 195: u = 0 + 195*2 = 390, B = 224722, arrivals 75/59. -/
theorem cell0_arrivals :
    iter 75 224722 = 1 ∧ iter 59 2022497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224722 ↔ P 2022497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 224722 = iter 74 2022497 := by
  decide +kernel
/-- Cell 1 at j = 195: u = 1 + 195*4 = 781, B = 449938, arrivals 84/60. -/
theorem cell1_arrivals :
    iter 84 449938 = 1 ∧ iter 60 4049441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449938 ↔ P 4049441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 449938 = iter 83 4049441 := by
  decide +kernel
/-- Cell 2 at j = 195: u = 7 + 195*8 = 1567, B = 902674, arrivals 77/61. -/
theorem cell2_arrivals :
    iter 77 902674 = 1 ∧ iter 61 8124065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902674 ↔ P 8124065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 2. -/
theorem cell2_meet : iter 76 902674 = iter 76 8124065 := by
  decide +kernel
/-- Cell 3 at j = 195: u = 11 + 195*16 = 3131, B = 1803538, arrivals 86/116. -/
theorem cell3_arrivals :
    iter 86 1803538 = 1 ∧ iter 116 16231841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1803538 ↔ P 16231841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 1803538 = iter 115 16231841 := by
  decide +kernel
/-- Cell 4 at j = 195: u = 19 + 195*32 = 6259, B = 3605266, arrivals 63/147. -/
theorem cell4_arrivals :
    iter 63 3605266 = 1 ∧ iter 147 32447393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3605266 ↔ P 32447393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 3605266 = iter 146 32447393 := by
  decide +kernel
/-- Cell 5 at j = 195: u = 3 + 195*64 = 12483, B = 7190290, arrivals 153/96. -/
theorem cell5_arrivals :
    iter 153 7190290 = 1 ∧ iter 96 64712609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7190290 ↔ P 64712609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7190290 ≠ iter k 64712609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 195: u = 99 + 195*128 = 25059, B = 14434066, arrivals 192/116. -/
theorem cell6_arrivals :
    iter 192 14434066 = 1 ∧ iter 116 129906593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14434066 ↔ P 129906593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 14434066 = iter 191 129906593 := by
  decide +kernel
/-- Cell 7 at j = 195: u = 35 + 195*256 = 49955, B = 28774162, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 28774162 = 1 ∧ iter 82 258967457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28774162 ↔ P 258967457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 54074. -/
theorem cell7_meet : iter 36 28774162 = iter 36 258967457 := by
  decide +kernel
/-- Cell 8 at j = 195: u = 419 + 195*512 = 100259, B = 57749266, arrivals 156/118. -/
theorem cell8_arrivals :
    iter 156 57749266 = 1 ∧ iter 118 519743393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57749266 ↔ P 519743393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 57749266 = iter 155 519743393 := by
  decide +kernel
/-- Cell 9 at j = 195: u = 675 + 195*1024 = 200355, B = 115404562, arrivals 100/168. -/
theorem cell9_arrivals :
    iter 100 115404562 = 1 ∧ iter 168 1038641057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115404562 ↔ P 1038641057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 115404562 = iter 167 1038641057 := by
  decide +kernel
/-- Cell 10 at j = 195: u = 163 + 195*2048 = 399523, B = 230125330, arrivals 196/158. -/
theorem cell10_arrivals :
    iter 196 230125330 = 1 ∧ iter 158 2071127969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230125330 ↔ P 2071127969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 230125330 = iter 195 2071127969 := by
  decide +kernel
/-- Cell 11 at j = 195: u = 1187 + 195*4096 = 799907, B = 460746514, arrivals 70/140. -/
theorem cell11_arrivals :
    iter 70 460746514 = 1 ∧ iter 140 4146718625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460746514 ↔ P 4146718625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 460746514 = iter 139 4146718625 := by
  decide +kernel
/-- Cell 12 at j = 195: u = 7331 + 195*8192 = 1604771, B = 924348178, arrivals 179/141. -/
theorem cell12_arrivals :
    iter 179 924348178 = 1 ∧ iter 141 8319133601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924348178 ↔ P 8319133601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 924348178 = iter 178 8319133601 := by
  decide +kernel
/-- Cell 13 at j = 195: u = 3235 + 195*16384 = 3198115, B = 1842114322, arrivals 142/142. -/
theorem cell13_arrivals :
    iter 142 1842114322 = 1 ∧ iter 142 16579028897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1842114322 ↔ P 16579028897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 105509. -/
theorem cell13_meet : iter 87 1842114322 = iter 87 16579028897 := by
  decide +kernel
/-- Cell 14 at j = 195: u = 11427 + 195*32768 = 6401187, B = 3687083794, arrivals 73/162. -/
theorem cell14_arrivals :
    iter 73 3687083794 = 1 ∧ iter 162 33183754145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3687083794 ↔ P 33183754145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3687083794 ≠ iter k 33183754145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 195: u = 27811 + 195*131072 = 25586851, B = 14738026258, arrivals 183/107. -/
theorem cell16_arrivals :
    iter 183 14738026258 = 1 ∧ iter 107 132642236321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14738026258 ↔ P 132642236321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 14738026258 = iter 182 132642236321 := by
  decide +kernel
/-- Cell 17 at j = 195: u = 224419 + 195*262144 = 51342499, B = 29573279506, arrivals 138/203. -/
theorem cell17_arrivals :
    iter 138 29573279506 = 1 ∧ iter 203 266159515553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29573279506 ↔ P 266159515553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 29573279506 ≠ iter k 266159515553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 195: u = 93347 + 195*524288 = 102329507, B = 58941796114, arrivals 109/161. -/
theorem cell18_arrivals :
    iter 109 58941796114 = 1 ∧ iter 161 530476165025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58941796114 ↔ P 530476165025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 160, value 2. -/
theorem cell18_meet : iter 160 58941796114 = iter 160 530476165025 := by
  decide +kernel
/-- Cell 28 at j = 195: u = 409824419 + 195*452984832 = 88741866659, B = 51115315195666, arrivals 190/152. -/
theorem cell28_arrivals :
    iter 190 51115315195666 = 1 ∧ iter 152 460037836760993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51115315195666 ↔ P 460037836760993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 189, value 2. -/
theorem cell28_meet : iter 189 51115315195666 = iter 189 460037836760993 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 195: [5, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7190290 ≠ iter k 64712609 ∧
    iter k 3687083794 ≠ iter k 33183754145 ∧
    iter k 29573279506 ≠ iter k 266159515553 :=
  ⟨cell5_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ195
