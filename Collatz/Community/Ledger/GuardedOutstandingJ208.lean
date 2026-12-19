set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 208.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 208, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 208 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 208.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ208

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










/-- Cell 0 at j = 208: u = 0 + 208*2 = 416, B = 239698, arrivals 137/83. -/
theorem cell0_arrivals :
    iter 137 239698 = 1 ∧ iter 83 2157281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239698 ↔ P 2157281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 239698 = iter 136 2157281 := by
  decide +kernel
/-- Cell 1 at j = 208: u = 1 + 208*4 = 833, B = 479890, arrivals 49/81. -/
theorem cell1_arrivals :
    iter 49 479890 = 1 ∧ iter 81 4319009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479890 ↔ P 4319009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 2. -/
theorem cell1_meet : iter 80 479890 = iter 80 4319009 := by
  decide +kernel
/-- Cell 2 at j = 208: u = 7 + 208*8 = 1671, B = 962578, arrivals 104/177. -/
theorem cell2_arrivals :
    iter 104 962578 = 1 ∧ iter 177 8663201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962578 ↔ P 8663201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 962578 ≠ iter k 8663201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 208: u = 11 + 208*16 = 3339, B = 1923346, arrivals 67/83. -/
theorem cell3_arrivals :
    iter 67 1923346 = 1 ∧ iter 83 17310113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1923346 ↔ P 17310113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 2. -/
theorem cell3_meet : iter 82 1923346 = iter 82 17310113 := by
  decide +kernel
/-- Cell 4 at j = 208: u = 19 + 208*32 = 6675, B = 3844882, arrivals 114/160. -/
theorem cell4_arrivals :
    iter 114 3844882 = 1 ∧ iter 160 34603937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3844882 ↔ P 34603937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 3844882 = iter 159 34603937 := by
  decide +kernel
/-- Cell 5 at j = 208: u = 3 + 208*64 = 13315, B = 7669522, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 7669522 = 1 ∧ iter 142 69025697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7669522 ↔ P 69025697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 290. -/
theorem cell5_meet : iter 67 7669522 = iter 67 69025697 := by
  decide +kernel
/-- Cell 6 at j = 208: u = 99 + 208*128 = 26723, B = 15392530, arrivals 143/138. -/
theorem cell6_arrivals :
    iter 143 15392530 = 1 ∧ iter 138 138532769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15392530 ↔ P 138532769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15392530 ≠ iter k 138532769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 208: u = 35 + 208*256 = 53283, B = 30691090, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 30691090 = 1 ∧ iter 87 276219809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30691090 ↔ P 276219809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3072575. -/
theorem cell7_meet : iter 16 30691090 = iter 16 276219809 := by
  decide +kernel
/-- Cell 8 at j = 208: u = 419 + 208*512 = 106915, B = 61583122, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 61583122 = 1 ∧ iter 126 554248097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61583122 ↔ P 554248097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 4623950. -/
theorem cell8_meet : iter 18 61583122 = iter 18 554248097 := by
  decide +kernel
/-- Cell 9 at j = 208: u = 675 + 208*1024 = 213667, B = 123072274, arrivals 92/119. -/
theorem cell9_arrivals :
    iter 92 123072274 = 1 ∧ iter 119 1107650465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123072274 ↔ P 1107650465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 123072274 ≠ iter k 1107650465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 208: u = 163 + 208*2048 = 426147, B = 245460754, arrivals 90/204. -/
theorem cell10_arrivals :
    iter 90 245460754 = 1 ∧ iter 204 2209146785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245460754 ↔ P 2209146785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 245460754 = iter 203 2209146785 := by
  decide +kernel
/-- Cell 11 at j = 208: u = 1187 + 208*4096 = 853155, B = 491417362, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 491417362 = 1 ∧ iter 148 4422756257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491417362 ↔ P 4422756257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 60, value 3251. -/
theorem cell11_meet : iter 60 491417362 = iter 60 4422756257 := by
  decide +kernel
/-- Cell 12 at j = 208: u = 7331 + 208*8192 = 1711267, B = 985689874, arrivals 114/206. -/
theorem cell12_arrivals :
    iter 114 985689874 = 1 ∧ iter 206 8871208865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985689874 ↔ P 8871208865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 985689874 = iter 205 8871208865 := by
  decide +kernel
/-- Cell 13 at j = 208: u = 3235 + 208*16384 = 3411107, B = 1964797714, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 1964797714 = 1 ∧ iter 145 17683179425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1964797714 ↔ P 17683179425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 1505. -/
theorem cell13_meet : iter 117 1964797714 = iter 117 17683179425 := by
  decide +kernel
/-- Cell 14 at j = 208: u = 11427 + 208*32768 = 6827171, B = 3932450578, arrivals 146/146. -/
theorem cell14_arrivals :
    iter 146 3932450578 = 1 ∧ iter 146 35392055201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3932450578 ↔ P 35392055201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 5918681. -/
theorem cell14_meet : iter 49 3932450578 = iter 49 35392055201 := by
  decide +kernel
/-- Cell 16 at j = 208: u = 27811 + 208*131072 = 27290787, B = 15719493394, arrivals 145/218. -/
theorem cell16_arrivals :
    iter 145 15719493394 = 1 ∧ iter 218 141475440545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15719493394 ↔ P 141475440545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 15719493394 ≠ iter k 141475440545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 208: u = 224419 + 208*262144 = 54750371, B = 31536213778, arrivals 100/100. -/
theorem cell17_arrivals :
    iter 100 31536213778 = 1 ∧ iter 100 283825924001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31536213778 ↔ P 283825924001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 2612. -/
theorem cell17_meet : iter 79 31536213778 = iter 79 283825924001 := by
  decide +kernel
/-- Cell 18 at j = 208: u = 93347 + 208*524288 = 109145251, B = 62867664658, arrivals 155/193. -/
theorem cell18_arrivals :
    iter 155 62867664658 = 1 ∧ iter 193 565808981921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62867664658 ↔ P 565808981921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 62867664658 = iter 192 565808981921 := by
  decide +kernel
/-- Cell 28 at j = 208: u = 409824419 + 208*452984832 = 94630669475, B = 54507265617682, arrivals 171/282. -/
theorem cell28_arrivals :
    iter 171 54507265617682 = 1 ∧ iter 282 490565390559137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54507265617682 ↔ P 490565390559137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 54507265617682 ≠ iter k 490565390559137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 208: [2, 6, 9, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 962578 ≠ iter k 8663201 ∧
    iter k 15392530 ≠ iter k 138532769 ∧
    iter k 123072274 ≠ iter k 1107650465 ∧
    iter k 15719493394 ≠ iter k 141475440545 ∧
    iter k 54507265617682 ≠ iter k 490565390559137 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ208
