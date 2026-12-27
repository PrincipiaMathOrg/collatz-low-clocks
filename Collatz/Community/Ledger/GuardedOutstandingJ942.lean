set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 942.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 942, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 942 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 942.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ942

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










/-- Cell 0 at j = 942: u = 0 + 942*2 = 1884, B = 1085266, arrivals 163/136. -/
theorem cell0_arrivals :
    iter 163 1085266 = 1 ∧ iter 136 9767393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085266 ↔ P 9767393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1085266 ≠ iter k 9767393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 942: u = 1 + 942*4 = 3769, B = 2171026, arrivals 80/48. -/
theorem cell1_arrivals :
    iter 80 2171026 = 1 ∧ iter 48 19539233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2171026 ↔ P 19539233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 2. -/
theorem cell1_meet : iter 79 2171026 = iter 79 19539233 := by
  decide +kernel
/-- Cell 2 at j = 942: u = 7 + 942*8 = 7543, B = 4344850, arrivals 81/119. -/
theorem cell2_arrivals :
    iter 81 4344850 = 1 ∧ iter 119 39103649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4344850 ↔ P 39103649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 4344850 = iter 118 39103649 := by
  decide +kernel
/-- Cell 3 at j = 942: u = 11 + 942*16 = 15083, B = 8687890, arrivals 150/120. -/
theorem cell3_arrivals :
    iter 150 8687890 = 1 ∧ iter 120 78191009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8687890 ↔ P 78191009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 8687890 = iter 149 78191009 := by
  decide +kernel
/-- Cell 4 at j = 942: u = 19 + 942*32 = 30163, B = 17373970, arrivals 151/121. -/
theorem cell4_arrivals :
    iter 151 17373970 = 1 ∧ iter 121 156365729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17373970 ↔ P 156365729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 17373970 = iter 150 156365729 := by
  decide +kernel
/-- Cell 5 at j = 942: u = 3 + 942*64 = 60291, B = 34727698, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 34727698 = 1 ∧ iter 87 312549281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34727698 ↔ P 312549281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 123896. -/
theorem cell5_meet : iter 43 34727698 = iter 43 312549281 := by
  decide +kernel
/-- Cell 6 at j = 942: u = 99 + 942*128 = 120675, B = 69508882, arrivals 123/207. -/
theorem cell6_arrivals :
    iter 123 69508882 = 1 ∧ iter 207 625579937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69508882 ↔ P 625579937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 206, value 2. -/
theorem cell6_meet : iter 206 69508882 = iter 206 625579937 := by
  decide +kernel
/-- Cell 7 at j = 942: u = 35 + 942*256 = 241187, B = 138923794, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 138923794 = 1 ∧ iter 151 1250314145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138923794 ↔ P 1250314145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 1466867. -/
theorem cell7_meet : iter 24 138923794 = iter 24 1250314145 := by
  decide +kernel
/-- Cell 8 at j = 942: u = 419 + 942*512 = 482723, B = 278048530, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 278048530 = 1 ∧ iter 163 2502436769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278048530 ↔ P 2502436769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 31315781. -/
theorem cell8_meet : iter 19 278048530 = iter 19 2502436769 := by
  decide +kernel
/-- Cell 9 at j = 942: u = 675 + 942*1024 = 965283, B = 556003090, arrivals 126/156. -/
theorem cell9_arrivals :
    iter 126 556003090 = 1 ∧ iter 156 5004027809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556003090 ↔ P 5004027809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 556003090 = iter 155 5004027809 := by
  decide +kernel
/-- Cell 10 at j = 942: u = 163 + 942*2048 = 1929379, B = 1111322386, arrivals 165/111. -/
theorem cell10_arrivals :
    iter 165 1111322386 = 1 ∧ iter 111 10001901473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111322386 ↔ P 10001901473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 1111322386 = iter 164 10001901473 := by
  decide +kernel
/-- Cell 11 at j = 942: u = 1187 + 942*4096 = 3859619, B = 2223140626, arrivals 90/158. -/
theorem cell11_arrivals :
    iter 90 2223140626 = 1 ∧ iter 158 20008265633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2223140626 ↔ P 20008265633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 2223140626 = iter 157 20008265633 := by
  decide +kernel
/-- Cell 12 at j = 942: u = 7331 + 942*8192 = 7724195, B = 4449136402, arrivals 91/167. -/
theorem cell12_arrivals :
    iter 91 4449136402 = 1 ∧ iter 167 40042227617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4449136402 ↔ P 40042227617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 4449136402 = iter 166 40042227617 := by
  decide +kernel
/-- Cell 13 at j = 942: u = 3235 + 942*16384 = 15436963, B = 8891690770, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 8891690770 = 1 ∧ iter 114 80025216929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8891690770 ↔ P 80025216929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 59411882. -/
theorem cell13_meet : iter 31 8891690770 = iter 31 80025216929 := by
  decide +kernel
/-- Cell 14 at j = 942: u = 11427 + 942*32768 = 30878883, B = 17786236690, arrivals 93/226. -/
theorem cell14_arrivals :
    iter 93 17786236690 = 1 ∧ iter 226 160076130209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17786236690 ↔ P 160076130209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17786236690 ≠ iter k 160076130209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 942: u = 27811 + 942*131072 = 123497635, B = 71134637842, arrivals 160/163. -/
theorem cell16_arrivals :
    iter 160 71134637842 = 1 ∧ iter 163 640211740577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71134637842 ↔ P 640211740577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 71134637842 ≠ iter k 640211740577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 942: u = 224419 + 942*262144 = 247164067, B = 142366502674, arrivals 88/172. -/
theorem cell17_arrivals :
    iter 88 142366502674 = 1 ∧ iter 172 1281298524065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142366502674 ↔ P 1281298524065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 142366502674 = iter 171 1281298524065 := by
  decide +kernel
/-- Cell 18 at j = 942: u = 93347 + 942*524288 = 493972643, B = 284528242450, arrivals 181/200. -/
theorem cell18_arrivals :
    iter 181 284528242450 = 1 ∧ iter 200 2560754182049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284528242450 ↔ P 2560754182049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 284528242450 ≠ iter k 2560754182049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 942: u = 409824419 + 942*452984832 = 427121536163, B = 246022004829970, arrivals 167/140. -/
theorem cell28_arrivals :
    iter 167 246022004829970 = 1 ∧ iter 140 2214198043469729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246022004829970 ↔ P 2214198043469729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 246022004829970 ≠ iter k 2214198043469729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 942: [0, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1085266 ≠ iter k 9767393 ∧
    iter k 17786236690 ≠ iter k 160076130209 ∧
    iter k 71134637842 ≠ iter k 640211740577 ∧
    iter k 284528242450 ≠ iter k 2560754182049 ∧
    iter k 246022004829970 ≠ iter k 2214198043469729 :=
  ⟨cell0_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ942
