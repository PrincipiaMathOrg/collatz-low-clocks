set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 163.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 163, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 163 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 163.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ163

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










/-- Cell 0 at j = 163: u = 0 + 163*2 = 326, B = 187858, arrivals 73/162. -/
theorem cell0_arrivals :
    iter 73 187858 = 1 ∧ iter 162 1690721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187858 ↔ P 1690721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 187858 ≠ iter k 1690721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 163: u = 1 + 163*4 = 653, B = 376210, arrivals 106/44. -/
theorem cell1_arrivals :
    iter 106 376210 = 1 ∧ iter 44 3385889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376210 ↔ P 3385889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 376210 = iter 105 3385889 := by
  decide +kernel
/-- Cell 2 at j = 163: u = 7 + 163*8 = 1311, B = 755218, arrivals 118/118. -/
theorem cell2_arrivals :
    iter 118 755218 = 1 ∧ iter 118 6796961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755218 ↔ P 6796961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 4259. -/
theorem cell2_meet : iter 36 755218 = iter 36 6796961 := by
  decide +kernel
/-- Cell 3 at j = 163: u = 11 + 163*16 = 2619, B = 1508626, arrivals 89/111. -/
theorem cell3_arrivals :
    iter 89 1508626 = 1 ∧ iter 111 13577633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1508626 ↔ P 13577633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 1508626 = iter 110 13577633 := by
  decide +kernel
/-- Cell 4 at j = 163: u = 19 + 163*32 = 5235, B = 3015442, arrivals 166/109. -/
theorem cell4_arrivals :
    iter 166 3015442 = 1 ∧ iter 109 27138977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3015442 ↔ P 27138977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3015442 ≠ iter k 27138977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 163: u = 3 + 163*64 = 10435, B = 6010642, arrivals 78/129. -/
theorem cell5_arrivals :
    iter 78 6010642 = 1 ∧ iter 129 54095777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6010642 ↔ P 54095777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6010642 ≠ iter k 54095777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 163: u = 99 + 163*128 = 20963, B = 12074770, arrivals 149/168. -/
theorem cell6_arrivals :
    iter 149 12074770 = 1 ∧ iter 168 108672929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12074770 ↔ P 108672929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 12074770 ≠ iter k 108672929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 163: u = 35 + 163*256 = 41763, B = 24055570, arrivals 169/112. -/
theorem cell7_arrivals :
    iter 169 24055570 = 1 ∧ iter 112 216500129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24055570 ↔ P 216500129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 24055570 ≠ iter k 216500129 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 163: u = 419 + 163*512 = 83875, B = 48312082, arrivals 143/151. -/
theorem cell8_arrivals :
    iter 143 48312082 = 1 ∧ iter 151 434808737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48312082 ↔ P 434808737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 150, value 2. -/
theorem cell8_meet : iter 150 48312082 = iter 150 434808737 := by
  decide +kernel
/-- Cell 9 at j = 163: u = 675 + 163*1024 = 167587, B = 96530194, arrivals 171/171. -/
theorem cell9_arrivals :
    iter 171 96530194 = 1 ∧ iter 171 868771745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96530194 ↔ P 868771745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 2765. -/
theorem cell9_meet : iter 88 96530194 = iter 88 868771745 := by
  decide +kernel
/-- Cell 10 at j = 163: u = 163 + 163*2048 = 333987, B = 192376594, arrivals 191/145. -/
theorem cell10_arrivals :
    iter 191 192376594 = 1 ∧ iter 145 1731389345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192376594 ↔ P 1731389345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 192376594 = iter 190 1731389345 := by
  decide +kernel
/-- Cell 11 at j = 163: u = 1187 + 163*4096 = 668835, B = 385249042, arrivals 100/116. -/
theorem cell11_arrivals :
    iter 100 385249042 = 1 ∧ iter 116 3467241377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385249042 ↔ P 3467241377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 115, value 2. -/
theorem cell11_meet : iter 115 385249042 = iter 115 3467241377 := by
  decide +kernel
/-- Cell 12 at j = 163: u = 7331 + 163*8192 = 1342627, B = 773353234, arrivals 101/174. -/
theorem cell12_arrivals :
    iter 101 773353234 = 1 ∧ iter 174 6960179105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773353234 ↔ P 6960179105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 773353234 ≠ iter k 6960179105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 163: u = 3235 + 163*16384 = 2673827, B = 1540124434, arrivals 186/175. -/
theorem cell13_arrivals :
    iter 186 1540124434 = 1 ∧ iter 175 13861119905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1540124434 ↔ P 13861119905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1540124434 ≠ iter k 13861119905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 163: u = 11427 + 163*32768 = 5352611, B = 3083104018, arrivals 138/176. -/
theorem cell14_arrivals :
    iter 138 3083104018 = 1 ∧ iter 176 27747936161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3083104018 ↔ P 27747936161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 3083104018 = iter 175 27747936161 := by
  decide +kernel
/-- Cell 16 at j = 163: u = 27811 + 163*131072 = 21392547, B = 12322107154, arrivals 89/89. -/
theorem cell16_arrivals :
    iter 89 12322107154 = 1 ∧ iter 89 110898964385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12322107154 ↔ P 110898964385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 36592445. -/
theorem cell16_meet : iter 29 12322107154 = iter 29 110898964385 := by
  decide +kernel
/-- Cell 17 at j = 163: u = 224419 + 163*262144 = 42953891, B = 24741441298, arrivals 179/217. -/
theorem cell17_arrivals :
    iter 179 24741441298 = 1 ∧ iter 217 222672971681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24741441298 ↔ P 222672971681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 24741441298 = iter 216 222672971681 := by
  decide +kernel
/-- Cell 18 at j = 163: u = 93347 + 163*524288 = 85552291, B = 49278119698, arrivals 161/191. -/
theorem cell18_arrivals :
    iter 161 49278119698 = 1 ∧ iter 191 443503077281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49278119698 ↔ P 443503077281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 49278119698 = iter 190 443503077281 := by
  decide +kernel
/-- Cell 28 at j = 163: u = 409824419 + 163*452984832 = 74246352035, B = 42765898772242, arrivals 250/223. -/
theorem cell28_arrivals :
    iter 250 42765898772242 = 1 ∧ iter 223 384893088950177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42765898772242 ↔ P 384893088950177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 42765898772242 ≠ iter k 384893088950177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 163: [0, 4, 5, 6, 7, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 187858 ≠ iter k 1690721 ∧
    iter k 3015442 ≠ iter k 27138977 ∧
    iter k 6010642 ≠ iter k 54095777 ∧
    iter k 12074770 ≠ iter k 108672929 ∧
    iter k 24055570 ≠ iter k 216500129 ∧
    iter k 773353234 ≠ iter k 6960179105 ∧
    iter k 1540124434 ≠ iter k 13861119905 ∧
    iter k 42765898772242 ≠ iter k 384893088950177 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ163
