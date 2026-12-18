set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 393.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 393, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 393 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 393.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ393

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










/-- Cell 0 at j = 393: u = 0 + 393*2 = 786, B = 452818, arrivals 103/92. -/
theorem cell0_arrivals :
    iter 103 452818 = 1 ∧ iter 92 4075361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452818 ↔ P 4075361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 452818 ≠ iter k 4075361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 393: u = 1 + 393*4 = 1573, B = 906130, arrivals 150/61. -/
theorem cell1_arrivals :
    iter 150 906130 = 1 ∧ iter 61 8155169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906130 ↔ P 8155169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 906130 ≠ iter k 8155169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 393: u = 7 + 393*8 = 3151, B = 1815058, arrivals 105/75. -/
theorem cell2_arrivals :
    iter 105 1815058 = 1 ∧ iter 75 16335521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1815058 ↔ P 16335521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 1815058 = iter 104 16335521 := by
  decide +kernel
/-- Cell 3 at j = 393: u = 11 + 393*16 = 6299, B = 3628306, arrivals 63/63. -/
theorem cell3_arrivals :
    iter 63 3628306 = 1 ∧ iter 63 32654753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3628306 ↔ P 32654753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 1379180. -/
theorem cell3_meet : iter 22 3628306 = iter 22 32654753 := by
  decide +kernel
/-- Cell 4 at j = 393: u = 19 + 393*32 = 12595, B = 7254802, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 7254802 = 1 ∧ iter 134 65293217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7254802 ↔ P 65293217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 3503. -/
theorem cell4_meet : iter 76 7254802 = iter 76 65293217 := by
  decide +kernel
/-- Cell 5 at j = 393: u = 3 + 393*64 = 25155, B = 14489362, arrivals 100/135. -/
theorem cell5_arrivals :
    iter 100 14489362 = 1 ∧ iter 135 130404257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14489362 ↔ P 130404257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14489362 ≠ iter k 130404257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 393: u = 99 + 393*128 = 50403, B = 29032210, arrivals 90/128. -/
theorem cell6_arrivals :
    iter 90 29032210 = 1 ∧ iter 128 261289889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29032210 ↔ P 261289889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 29032210 = iter 127 261289889 := by
  decide +kernel
/-- Cell 7 at j = 393: u = 35 + 393*256 = 100643, B = 57970450, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 57970450 = 1 ∧ iter 156 521734049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57970450 ↔ P 521734049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 8705387. -/
theorem cell7_meet : iter 17 57970450 = iter 17 521734049 := by
  decide +kernel
/-- Cell 8 at j = 393: u = 419 + 393*512 = 201635, B = 116141842, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 116141842 = 1 ∧ iter 84 1045276577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116141842 ↔ P 1045276577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 6540356. -/
theorem cell8_meet : iter 20 116141842 = iter 20 1045276577 := by
  decide +kernel
/-- Cell 9 at j = 393: u = 675 + 393*1024 = 403107, B = 232189714, arrivals 85/85. -/
theorem cell9_arrivals :
    iter 85 232189714 = 1 ∧ iter 85 2089707425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232189714 ↔ P 2089707425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 6537710. -/
theorem cell9_meet : iter 21 232189714 = iter 21 2089707425 := by
  decide +kernel
/-- Cell 10 at j = 393: u = 163 + 393*2048 = 805027, B = 463695634, arrivals 151/140. -/
theorem cell10_arrivals :
    iter 151 463695634 = 1 ∧ iter 140 4173260705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463695634 ↔ P 4173260705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 463695634 ≠ iter k 4173260705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 393: u = 1187 + 393*4096 = 1610915, B = 927887122, arrivals 71/141. -/
theorem cell11_arrivals :
    iter 71 927887122 = 1 ∧ iter 141 8350984097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927887122 ↔ P 8350984097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 927887122 = iter 140 8350984097 := by
  decide +kernel
/-- Cell 12 at j = 393: u = 7331 + 393*8192 = 3226787, B = 1858629394, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 1858629394 = 1 ∧ iter 134 16727664545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1858629394 ↔ P 16727664545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 982352. -/
theorem cell12_meet : iter 41 1858629394 = iter 41 16727664545 := by
  decide +kernel
/-- Cell 13 at j = 393: u = 3235 + 393*16384 = 6442147, B = 3710676754, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 3710676754 = 1 ∧ iter 162 33396090785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3710676754 ↔ P 33396090785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 2206379. -/
theorem cell13_meet : iter 44 3710676754 = iter 44 33396090785 := by
  decide +kernel
/-- Cell 14 at j = 393: u = 11427 + 393*32768 = 12889251, B = 7424208658, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 7424208658 = 1 ∧ iter 144 66817877921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7424208658 ↔ P 66817877921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 126, value 101. -/
theorem cell14_meet : iter 126 7424208658 = iter 126 66817877921 := by
  decide +kernel
/-- Cell 16 at j = 393: u = 27811 + 393*131072 = 51539107, B = 29686525714, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 29686525714 = 1 ∧ iter 111 267178731425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29686525714 ↔ P 267178731425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 157259. -/
theorem cell16_meet : iter 73 29686525714 = iter 73 267178731425 := by
  decide +kernel
/-- Cell 17 at j = 393: u = 224419 + 393*262144 = 103247011, B = 59470278418, arrivals 147/139. -/
theorem cell17_arrivals :
    iter 147 59470278418 = 1 ∧ iter 139 535232505761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59470278418 ↔ P 535232505761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 59470278418 = iter 146 535232505761 := by
  decide +kernel
/-- Cell 18 at j = 393: u = 93347 + 393*524288 = 206138531, B = 118735793938, arrivals 83/148. -/
theorem cell18_arrivals :
    iter 83 118735793938 = 1 ∧ iter 148 1068622145441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118735793938 ↔ P 1068622145441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 118735793938 ≠ iter k 1068622145441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 393: u = 409824419 + 393*452984832 = 178432863395, B = 102777329315602, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 102777329315602 = 1 ∧ iter 172 924995963840417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102777329315602 ↔ P 924995963840417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 48285732413. -/
theorem cell28_meet : iter 38 102777329315602 = iter 38 924995963840417 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 393: [0, 1, 5, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 452818 ≠ iter k 4075361 ∧
    iter k 906130 ≠ iter k 8155169 ∧
    iter k 14489362 ≠ iter k 130404257 ∧
    iter k 463695634 ≠ iter k 4173260705 ∧
    iter k 118735793938 ≠ iter k 1068622145441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ393
