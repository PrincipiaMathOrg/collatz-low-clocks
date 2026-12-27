set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3349.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3349, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3349 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3349.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3349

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










/-- Cell 0 at j = 3349: u = 0 + 3349*2 = 6698, B = 3858130, arrivals 52/52. -/
theorem cell0_arrivals :
    iter 52 3858130 = 1 ∧ iter 52 34723169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3858130 ↔ P 34723169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 244424. -/
theorem cell0_meet : iter 23 3858130 = iter 23 34723169 := by
  decide +kernel
/-- Cell 1 at j = 3349: u = 1 + 3349*4 = 13397, B = 7716754, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 7716754 = 1 ∧ iter 85 69450785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7716754 ↔ P 69450785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 206246. -/
theorem cell1_meet : iter 29 7716754 = iter 29 69450785 := by
  decide +kernel
/-- Cell 2 at j = 3349: u = 7 + 3349*8 = 26799, B = 15436306, arrivals 86/151. -/
theorem cell2_arrivals :
    iter 86 15436306 = 1 ∧ iter 151 138926753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15436306 ↔ P 138926753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15436306 ≠ iter k 138926753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3349: u = 11 + 3349*16 = 53595, B = 30870802, arrivals 90/55. -/
theorem cell3_arrivals :
    iter 90 30870802 = 1 ∧ iter 55 277837217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30870802 ↔ P 277837217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30870802 ≠ iter k 277837217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3349: u = 19 + 3349*32 = 107187, B = 61739794, arrivals 145/183. -/
theorem cell4_arrivals :
    iter 145 61739794 = 1 ∧ iter 183 555658145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61739794 ↔ P 555658145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 61739794 = iter 182 555658145 := by
  decide +kernel
/-- Cell 5 at j = 3349: u = 3 + 3349*64 = 214339, B = 123459346, arrivals 154/127. -/
theorem cell5_arrivals :
    iter 154 123459346 = 1 ∧ iter 127 1111134113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123459346 ↔ P 1111134113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 123459346 ≠ iter k 1111134113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3349: u = 99 + 3349*128 = 428771, B = 246972178, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 246972178 = 1 ∧ iter 155 2222749601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246972178 ↔ P 2222749601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 29703629. -/
theorem cell6_meet : iter 30 246972178 = iter 30 2222749601 := by
  decide +kernel
/-- Cell 7 at j = 3349: u = 35 + 3349*256 = 857379, B = 493850386, arrivals 129/186. -/
theorem cell7_arrivals :
    iter 129 493850386 = 1 ∧ iter 186 4444653473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493850386 ↔ P 4444653473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 493850386 ≠ iter k 4444653473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3349: u = 419 + 3349*512 = 1715107, B = 987901714, arrivals 60/60. -/
theorem cell8_arrivals :
    iter 60 987901714 = 1 ∧ iter 60 8891115425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987901714 ↔ P 8891115425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 41724164. -/
theorem cell8_meet : iter 22 987901714 = iter 22 8891115425 := by
  decide +kernel
/-- Cell 9 at j = 3349: u = 675 + 3349*1024 = 3430051, B = 1975709458, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1975709458 = 1 ∧ iter 96 17781385121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1975709458 ↔ P 17781385121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 1174763. -/
theorem cell9_meet : iter 44 1975709458 = iter 44 17781385121 := by
  decide +kernel
/-- Cell 10 at j = 3349: u = 163 + 3349*2048 = 6858915, B = 3950735122, arrivals 132/132. -/
theorem cell10_arrivals :
    iter 132 3950735122 = 1 ∧ iter 132 35556616097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3950735122 ↔ P 35556616097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 8036435. -/
theorem cell10_meet : iter 66 3950735122 = iter 66 35556616097 := by
  decide +kernel
/-- Cell 11 at j = 3349: u = 1187 + 3349*4096 = 13718691, B = 7901966098, arrivals 179/133. -/
theorem cell11_arrivals :
    iter 179 7901966098 = 1 ∧ iter 133 71117694881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7901966098 ↔ P 71117694881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 7901966098 = iter 178 71117694881 := by
  decide +kernel
/-- Cell 12 at j = 3349: u = 7331 + 3349*8192 = 27442339, B = 15806787346, arrivals 161/161. -/
theorem cell12_arrivals :
    iter 161 15806787346 = 1 ∧ iter 161 142261086113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15806787346 ↔ P 142261086113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 2126. -/
theorem cell12_meet : iter 110 15806787346 = iter 110 142261086113 := by
  decide +kernel
/-- Cell 13 at j = 3349: u = 3235 + 3349*16384 = 54873251, B = 31606992658, arrivals 100/200. -/
theorem cell13_arrivals :
    iter 100 31606992658 = 1 ∧ iter 200 284462933921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31606992658 ↔ P 284462933921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 31606992658 = iter 199 284462933921 := by
  decide +kernel
/-- Cell 14 at j = 3349: u = 11427 + 3349*32768 = 109751459, B = 63216840466, arrivals 239/136. -/
theorem cell14_arrivals :
    iter 239 63216840466 = 1 ∧ iter 136 568951564193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63216840466 ↔ P 568951564193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63216840466 ≠ iter k 568951564193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3349: u = 27811 + 3349*131072 = 438987939, B = 252857052946, arrivals 157/138. -/
theorem cell16_arrivals :
    iter 157 252857052946 = 1 ∧ iter 138 2275713476513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252857052946 ↔ P 2275713476513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 252857052946 ≠ iter k 2275713476513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3349: u = 224419 + 3349*262144 = 878144675, B = 505811332882, arrivals 139/169. -/
theorem cell17_arrivals :
    iter 139 505811332882 = 1 ∧ iter 169 4552301995937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505811332882 ↔ P 4552301995937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 505811332882 = iter 168 4552301995937 := by
  decide +kernel
/-- Cell 18 at j = 3349: u = 93347 + 3349*524288 = 1755933859, B = 1011417902866, arrivals 197/105. -/
theorem cell18_arrivals :
    iter 197 1011417902866 = 1 ∧ iter 105 9102761125793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011417902866 ↔ P 9102761125793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 1011417902866 = iter 196 9102761125793 := by
  decide +kernel
/-- Cell 28 at j = 3349: u = 409824419 + 3349*452984832 = 1517456026787, B = 874054671429394, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 874054671429394 = 1 ∧ iter 191 7866492042864545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874054671429394 ↔ P 7866492042864545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 143, value 2423. -/
theorem cell28_meet : iter 143 874054671429394 = iter 143 7866492042864545 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3349: [2, 3, 5, 7, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15436306 ≠ iter k 138926753 ∧
    iter k 30870802 ≠ iter k 277837217 ∧
    iter k 123459346 ≠ iter k 1111134113 ∧
    iter k 493850386 ≠ iter k 4444653473 ∧
    iter k 63216840466 ≠ iter k 568951564193 ∧
    iter k 252857052946 ≠ iter k 2275713476513 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3349
