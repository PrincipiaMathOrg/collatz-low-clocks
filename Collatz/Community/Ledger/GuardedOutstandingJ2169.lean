set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2169.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2169, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2169 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2169.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2169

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










/-- Cell 0 at j = 2169: u = 0 + 2169*2 = 4338, B = 2498770, arrivals 80/145. -/
theorem cell0_arrivals :
    iter 80 2498770 = 1 ∧ iter 145 22488929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2498770 ↔ P 22488929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2498770 ≠ iter k 22488929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2169: u = 1 + 2169*4 = 8677, B = 4998034, arrivals 108/146. -/
theorem cell1_arrivals :
    iter 108 4998034 = 1 ∧ iter 146 44982305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4998034 ↔ P 44982305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4998034 = iter 145 44982305 := by
  decide +kernel
/-- Cell 2 at j = 2169: u = 7 + 2169*8 = 17359, B = 9998866, arrivals 93/125. -/
theorem cell2_arrivals :
    iter 93 9998866 = 1 ∧ iter 125 89989793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9998866 ↔ P 89989793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 9998866 = iter 124 89989793 := by
  decide +kernel
/-- Cell 3 at j = 2169: u = 11 + 2169*16 = 34715, B = 19995922, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 19995922 = 1 ∧ iter 145 179963297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19995922 ↔ P 179963297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 3607400. -/
theorem cell3_meet : iter 31 19995922 = iter 31 179963297 := by
  decide +kernel
/-- Cell 4 at j = 2169: u = 19 + 2169*32 = 69427, B = 39990034, arrivals 95/127. -/
theorem cell4_arrivals :
    iter 95 39990034 = 1 ∧ iter 127 359910305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39990034 ↔ P 359910305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 39990034 = iter 126 359910305 := by
  decide +kernel
/-- Cell 5 at j = 2169: u = 3 + 2169*64 = 138819, B = 79959826, arrivals 212/128. -/
theorem cell5_arrivals :
    iter 212 79959826 = 1 ∧ iter 128 719638433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79959826 ↔ P 719638433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 79959826 = iter 211 719638433 := by
  decide +kernel
/-- Cell 6 at j = 2169: u = 99 + 2169*128 = 277731, B = 159973138, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 159973138 = 1 ∧ iter 83 1439758241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159973138 ↔ P 1439758241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 18017300. -/
theorem cell6_meet : iter 19 159973138 = iter 19 1439758241 := by
  decide +kernel
/-- Cell 7 at j = 2169: u = 35 + 2169*256 = 555299, B = 319852306, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 319852306 = 1 ∧ iter 122 2878670753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319852306 ↔ P 2878670753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 48032021. -/
theorem cell7_meet : iter 17 319852306 = iter 17 2878670753 := by
  decide +kernel
/-- Cell 8 at j = 2169: u = 419 + 2169*512 = 1110947, B = 639905554, arrivals 88/115. -/
theorem cell8_arrivals :
    iter 88 639905554 = 1 ∧ iter 115 5759149985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639905554 ↔ P 5759149985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 639905554 ≠ iter k 5759149985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2169: u = 675 + 2169*1024 = 2221731, B = 1279717138, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1279717138 = 1 ∧ iter 132 11517454241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1279717138 ↔ P 11517454241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 1521848. -/
theorem cell9_meet : iter 43 1279717138 = iter 43 11517454241 := by
  decide +kernel
/-- Cell 10 at j = 2169: u = 163 + 2169*2048 = 4442275, B = 2558750482, arrivals 87/90. -/
theorem cell10_arrivals :
    iter 87 2558750482 = 1 ∧ iter 90 23028754337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2558750482 ↔ P 23028754337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2558750482 ≠ iter k 23028754337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2169: u = 1187 + 2169*4096 = 8885411, B = 5117996818, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5117996818 = 1 ∧ iter 134 46061971361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5117996818 ↔ P 46061971361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 81059735. -/
theorem cell11_meet : iter 25 5117996818 = iter 25 46061971361 := by
  decide +kernel
/-- Cell 12 at j = 2169: u = 7331 + 2169*8192 = 17775779, B = 10238848786, arrivals 119/135. -/
theorem cell12_arrivals :
    iter 119 10238848786 = 1 ∧ iter 135 92149639073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10238848786 ↔ P 92149639073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 10238848786 = iter 134 92149639073 := by
  decide +kernel
/-- Cell 13 at j = 2169: u = 3235 + 2169*16384 = 35540131, B = 20471115538, arrivals 158/136. -/
theorem cell13_arrivals :
    iter 158 20471115538 = 1 ∧ iter 136 184240039841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20471115538 ↔ P 184240039841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 20471115538 = iter 157 184240039841 := by
  decide +kernel
/-- Cell 14 at j = 2169: u = 11427 + 2169*32768 = 71085219, B = 40945086226, arrivals 194/159. -/
theorem cell14_arrivals :
    iter 194 40945086226 = 1 ∧ iter 159 368505776033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40945086226 ↔ P 368505776033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40945086226 ≠ iter k 368505776033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2169: u = 27811 + 2169*131072 = 284322979, B = 163770035986, arrivals 96/96. -/
theorem cell16_arrivals :
    iter 96 163770035986 = 1 ∧ iter 96 1473930323873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163770035986 ↔ P 1473930323873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 121585250. -/
theorem cell16_meet : iter 31 163770035986 = iter 31 1473930323873 := by
  decide +kernel
/-- Cell 17 at j = 2169: u = 224419 + 2169*262144 = 568814755, B = 327637298962, arrivals 140/197. -/
theorem cell17_arrivals :
    iter 140 327637298962 = 1 ∧ iter 197 2948735690657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327637298962 ↔ P 2948735690657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 327637298962 ≠ iter k 2948735690657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2169: u = 93347 + 2169*524288 = 1137274019, B = 655069835026, arrivals 141/163. -/
theorem cell18_arrivals :
    iter 141 655069835026 = 1 ∧ iter 163 5895628515233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655069835026 ↔ P 5895628515233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 655069835026 = iter 162 5895628515233 := by
  decide +kernel
/-- Cell 28 at j = 2169: u = 409824419 + 2169*452984832 = 982933925027, B = 566169940815634, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 566169940815634 = 1 ∧ iter 184 5095529467340705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566169940815634 ↔ P 5095529467340705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 463358. -/
theorem cell28_meet : iter 92 566169940815634 = iter 92 5095529467340705 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2169: [0, 8, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2498770 ≠ iter k 22488929 ∧
    iter k 639905554 ≠ iter k 5759149985 ∧
    iter k 2558750482 ≠ iter k 23028754337 ∧
    iter k 40945086226 ≠ iter k 368505776033 ∧
    iter k 327637298962 ≠ iter k 2948735690657 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2169
