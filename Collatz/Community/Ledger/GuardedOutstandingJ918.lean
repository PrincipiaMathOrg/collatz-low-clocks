set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 918.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 918, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 918 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 918.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ918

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










/-- Cell 0 at j = 918: u = 0 + 918*2 = 1836, B = 1057618, arrivals 117/109. -/
theorem cell0_arrivals :
    iter 117 1057618 = 1 ∧ iter 109 9518561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057618 ↔ P 9518561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 1057618 = iter 116 9518561 := by
  decide +kernel
/-- Cell 1 at j = 918: u = 1 + 918*4 = 3673, B = 2115730, arrivals 102/110. -/
theorem cell1_arrivals :
    iter 102 2115730 = 1 ∧ iter 110 19041569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2115730 ↔ P 19041569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 2115730 = iter 109 19041569 := by
  decide +kernel
/-- Cell 2 at j = 918: u = 7 + 918*8 = 7351, B = 4234258, arrivals 100/168. -/
theorem cell2_arrivals :
    iter 100 4234258 = 1 ∧ iter 168 38108321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4234258 ↔ P 38108321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 4234258 = iter 167 38108321 := by
  decide +kernel
/-- Cell 3 at j = 918: u = 11 + 918*16 = 14699, B = 8466706, arrivals 74/120. -/
theorem cell3_arrivals :
    iter 74 8466706 = 1 ∧ iter 120 76200353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8466706 ↔ P 76200353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 8466706 = iter 119 76200353 := by
  decide +kernel
/-- Cell 4 at j = 918: u = 19 + 918*32 = 29395, B = 16931602, arrivals 132/178. -/
theorem cell4_arrivals :
    iter 132 16931602 = 1 ∧ iter 178 152384417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16931602 ↔ P 152384417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 16931602 = iter 177 152384417 := by
  decide +kernel
/-- Cell 5 at j = 918: u = 3 + 918*64 = 58755, B = 33842962, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 33842962 = 1 ∧ iter 122 304586657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33842962 ↔ P 304586657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 241481. -/
theorem cell5_meet : iter 42 33842962 = iter 42 304586657 := by
  decide +kernel
/-- Cell 6 at j = 918: u = 99 + 918*128 = 117603, B = 67739410, arrivals 123/107. -/
theorem cell6_arrivals :
    iter 123 67739410 = 1 ∧ iter 107 609654689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67739410 ↔ P 609654689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 67739410 = iter 122 609654689 := by
  decide +kernel
/-- Cell 7 at j = 918: u = 35 + 918*256 = 235043, B = 135384850, arrivals 116/200. -/
theorem cell7_arrivals :
    iter 116 135384850 = 1 ∧ iter 200 1218463649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135384850 ↔ P 1218463649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 199, value 2. -/
theorem cell7_meet : iter 199 135384850 = iter 199 1218463649 := by
  decide +kernel
/-- Cell 8 at j = 918: u = 419 + 918*512 = 470435, B = 270970642, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 270970642 = 1 ∧ iter 125 2438735777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270970642 ↔ P 2438735777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 871031. -/
theorem cell8_meet : iter 59 270970642 = iter 59 2438735777 := by
  decide +kernel
/-- Cell 9 at j = 918: u = 675 + 918*1024 = 940707, B = 541847314, arrivals 183/80. -/
theorem cell9_arrivals :
    iter 183 541847314 = 1 ∧ iter 80 4876625825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541847314 ↔ P 4876625825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 541847314 ≠ iter k 4876625825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 918: u = 163 + 918*2048 = 1880227, B = 1083010834, arrivals 127/195. -/
theorem cell10_arrivals :
    iter 127 1083010834 = 1 ∧ iter 195 9747097505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083010834 ↔ P 9747097505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 1083010834 = iter 194 9747097505 := by
  decide +kernel
/-- Cell 11 at j = 918: u = 1187 + 918*4096 = 3761315, B = 2166517522, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 2166517522 = 1 ∧ iter 185 19498657697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2166517522 ↔ P 19498657697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 28952174. -/
theorem cell11_meet : iter 30 2166517522 = iter 30 19498657697 := by
  decide +kernel
/-- Cell 12 at j = 918: u = 7331 + 918*8192 = 7527587, B = 4335890194, arrivals 140/129. -/
theorem cell12_arrivals :
    iter 140 4335890194 = 1 ∧ iter 129 39023011745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4335890194 ↔ P 39023011745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4335890194 ≠ iter k 39023011745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 918: u = 3235 + 918*16384 = 15043747, B = 8665198354, arrivals 271/198. -/
theorem cell13_arrivals :
    iter 271 8665198354 = 1 ∧ iter 198 77986785185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8665198354 ↔ P 77986785185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8665198354 ≠ iter k 77986785185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 918: u = 11427 + 918*32768 = 30092451, B = 17333251858, arrivals 131/188. -/
theorem cell14_arrivals :
    iter 131 17333251858 = 1 ∧ iter 188 155999266721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17333251858 ↔ P 155999266721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17333251858 ≠ iter k 155999266721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 918: u = 27811 + 918*131072 = 120351907, B = 69322698514, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 69322698514 = 1 ∧ iter 209 623904286625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69322698514 ↔ P 623904286625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 5152430. -/
theorem cell16_meet : iter 47 69322698514 = iter 47 623904286625 := by
  decide +kernel
/-- Cell 17 at j = 918: u = 224419 + 918*262144 = 240872611, B = 138742624018, arrivals 118/134. -/
theorem cell17_arrivals :
    iter 118 138742624018 = 1 ∧ iter 134 1248683616161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138742624018 ↔ P 1248683616161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 138742624018 = iter 133 1248683616161 := by
  decide +kernel
/-- Cell 18 at j = 918: u = 93347 + 918*524288 = 481389731, B = 277280485138, arrivals 135/154. -/
theorem cell18_arrivals :
    iter 135 277280485138 = 1 ∧ iter 154 2495524366241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277280485138 ↔ P 2495524366241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 277280485138 ≠ iter k 2495524366241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 918: u = 409824419 + 918*452984832 = 416249900195, B = 239759942512402, arrivals 254/178. -/
theorem cell28_arrivals :
    iter 254 239759942512402 = 1 ∧ iter 178 2157839482611617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239759942512402 ↔ P 2157839482611617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 239759942512402 = iter 253 2157839482611617 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 918: [9, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 541847314 ≠ iter k 4876625825 ∧
    iter k 4335890194 ≠ iter k 39023011745 ∧
    iter k 8665198354 ≠ iter k 77986785185 ∧
    iter k 17333251858 ≠ iter k 155999266721 ∧
    iter k 277280485138 ≠ iter k 2495524366241 :=
  ⟨cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ918
