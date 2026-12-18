set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 181.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 181, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 181 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 181.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ181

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










/-- Cell 0 at j = 181: u = 0 + 181*2 = 362, B = 208594, arrivals 56/56. -/
theorem cell0_arrivals :
    iter 56 208594 = 1 ∧ iter 56 1877345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208594 ↔ P 1877345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 74. -/
theorem cell0_meet : iter 40 208594 = iter 40 1877345 := by
  decide +kernel
/-- Cell 1 at j = 181: u = 1 + 181*4 = 725, B = 417682, arrivals 114/76. -/
theorem cell1_arrivals :
    iter 114 417682 = 1 ∧ iter 76 3759137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417682 ↔ P 3759137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 417682 = iter 113 3759137 := by
  decide +kernel
/-- Cell 2 at j = 181: u = 7 + 181*8 = 1455, B = 838162, arrivals 77/115. -/
theorem cell2_arrivals :
    iter 77 838162 = 1 ∧ iter 115 7543457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838162 ↔ P 7543457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 838162 = iter 114 7543457 := by
  decide +kernel
/-- Cell 3 at j = 181: u = 11 + 181*16 = 2907, B = 1674514, arrivals 78/78. -/
theorem cell3_arrivals :
    iter 78 1674514 = 1 ∧ iter 78 15070625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1674514 ↔ P 15070625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 1181. -/
theorem cell3_meet : iter 39 1674514 = iter 39 15070625 := by
  decide +kernel
/-- Cell 4 at j = 181: u = 19 + 181*32 = 5811, B = 3347218, arrivals 136/182. -/
theorem cell4_arrivals :
    iter 136 3347218 = 1 ∧ iter 182 30124961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3347218 ↔ P 30124961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 181, value 2. -/
theorem cell4_meet : iter 181 3347218 = iter 181 30124961 := by
  decide +kernel
/-- Cell 5 at j = 181: u = 3 + 181*64 = 11587, B = 6674194, arrivals 80/110. -/
theorem cell5_arrivals :
    iter 80 6674194 = 1 ∧ iter 110 60067745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6674194 ↔ P 60067745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 109, value 2. -/
theorem cell5_meet : iter 109 6674194 = iter 109 60067745 := by
  decide +kernel
/-- Cell 6 at j = 181: u = 99 + 181*128 = 23267, B = 13401874, arrivals 165/81. -/
theorem cell6_arrivals :
    iter 165 13401874 = 1 ∧ iter 81 120616865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13401874 ↔ P 120616865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 13401874 = iter 164 120616865 := by
  decide +kernel
/-- Cell 7 at j = 181: u = 35 + 181*256 = 46371, B = 26709778, arrivals 96/112. -/
theorem cell7_arrivals :
    iter 96 26709778 = 1 ∧ iter 112 240388001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26709778 ↔ P 240388001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 2. -/
theorem cell7_meet : iter 111 26709778 = iter 111 240388001 := by
  decide +kernel
/-- Cell 8 at j = 181: u = 419 + 181*512 = 93091, B = 53620498, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 53620498 = 1 ∧ iter 113 482584481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53620498 ↔ P 482584481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 7643261. -/
theorem cell8_meet : iter 25 53620498 = iter 25 482584481 := by
  decide +kernel
/-- Cell 9 at j = 181: u = 675 + 181*1024 = 186019, B = 107147026, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 107147026 = 1 ∧ iter 98 964323233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107147026 ↔ P 964323233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 3394028. -/
theorem cell9_meet : iter 24 107147026 = iter 24 964323233 := by
  decide +kernel
/-- Cell 10 at j = 181: u = 163 + 181*2048 = 370851, B = 213610258, arrivals 85/85. -/
theorem cell10_arrivals :
    iter 85 213610258 = 1 ∧ iter 85 1922492321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213610258 ↔ P 1922492321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 254027. -/
theorem cell10_meet : iter 43 213610258 = iter 43 1922492321 := by
  decide +kernel
/-- Cell 11 at j = 181: u = 1187 + 181*4096 = 742563, B = 427716370, arrivals 86/86. -/
theorem cell11_arrivals :
    iter 86 427716370 = 1 ∧ iter 86 3849447329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427716370 ↔ P 3849447329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 17147315. -/
theorem cell11_meet : iter 30 427716370 = iter 30 3849447329 := by
  decide +kernel
/-- Cell 12 at j = 181: u = 7331 + 181*8192 = 1490083, B = 858287890, arrivals 163/163. -/
theorem cell12_arrivals :
    iter 163 858287890 = 1 ∧ iter 163 7724591009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858287890 ↔ P 7724591009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 258653. -/
theorem cell12_meet : iter 64 858287890 = iter 64 7724591009 := by
  decide +kernel
/-- Cell 13 at j = 181: u = 3235 + 181*16384 = 2968739, B = 1709993746, arrivals 229/172. -/
theorem cell13_arrivals :
    iter 229 1709993746 = 1 ∧ iter 172 15389943713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1709993746 ↔ P 15389943713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1709993746 ≠ iter k 15389943713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 181: u = 11427 + 181*32768 = 5942435, B = 3422842642, arrivals 116/116. -/
theorem cell14_arrivals :
    iter 116 3422842642 = 1 ∧ iter 116 30805583777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3422842642 ↔ P 30805583777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 508808. -/
theorem cell14_meet : iter 46 3422842642 = iter 46 30805583777 := by
  decide +kernel
/-- Cell 16 at j = 181: u = 27811 + 181*131072 = 23751843, B = 13681061650, arrivals 121/137. -/
theorem cell16_arrivals :
    iter 121 13681061650 = 1 ∧ iter 137 123129554849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13681061650 ↔ P 123129554849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 13681061650 = iter 136 123129554849 := by
  decide +kernel
/-- Cell 17 at j = 181: u = 224419 + 181*262144 = 47672483, B = 27459350290, arrivals 168/260. -/
theorem cell17_arrivals :
    iter 168 27459350290 = 1 ∧ iter 260 247134152609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27459350290 ↔ P 247134152609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 259, value 2. -/
theorem cell17_meet : iter 259 27459350290 = iter 259 247134152609 := by
  decide +kernel
/-- Cell 18 at j = 181: u = 93347 + 181*524288 = 94989475, B = 54713937682, arrivals 131/188. -/
theorem cell18_arrivals :
    iter 131 54713937682 = 1 ∧ iter 188 492425439137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54713937682 ↔ P 492425439137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 54713937682 ≠ iter k 492425439137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 181: u = 409824419 + 181*452984832 = 82400079011, B = 47462445510418, arrivals 128/128. -/
theorem cell28_arrivals :
    iter 128 47462445510418 = 1 ∧ iter 128 427162009593761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47462445510418 ↔ P 427162009593761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 3716382071. -/
theorem cell28_meet : iter 39 47462445510418 = iter 39 427162009593761 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 181: [13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1709993746 ≠ iter k 15389943713 ∧
    iter k 54713937682 ≠ iter k 492425439137 :=
  ⟨cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ181
