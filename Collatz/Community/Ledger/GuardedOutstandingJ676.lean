set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 676.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 676, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 676 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 676.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ676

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










/-- Cell 0 at j = 676: u = 0 + 676*2 = 1352, B = 778834, arrivals 145/102. -/
theorem cell0_arrivals :
    iter 145 778834 = 1 ∧ iter 102 7009505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778834 ↔ P 7009505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 778834 ≠ iter k 7009505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 676: u = 1 + 676*4 = 2705, B = 1558162, arrivals 108/100. -/
theorem cell1_arrivals :
    iter 108 1558162 = 1 ∧ iter 100 14023457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1558162 ↔ P 14023457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 1558162 = iter 107 14023457 := by
  decide +kernel
/-- Cell 2 at j = 676: u = 7 + 676*8 = 5415, B = 3119122, arrivals 120/120. -/
theorem cell2_arrivals :
    iter 120 3119122 = 1 ∧ iter 120 28072097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3119122 ↔ P 28072097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 55577. -/
theorem cell2_meet : iter 28 3119122 = iter 28 28072097 := by
  decide +kernel
/-- Cell 3 at j = 676: u = 11 + 676*16 = 10827, B = 6236434, arrivals 105/194. -/
theorem cell3_arrivals :
    iter 105 6236434 = 1 ∧ iter 194 56127905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6236434 ↔ P 56127905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6236434 ≠ iter k 56127905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 676: u = 19 + 676*32 = 21651, B = 12471058, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 12471058 = 1 ∧ iter 106 112239521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12471058 ↔ P 112239521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 702290. -/
theorem cell4_meet : iter 20 12471058 = iter 20 112239521 := by
  decide +kernel
/-- Cell 5 at j = 676: u = 3 + 676*64 = 43267, B = 24921874, arrivals 158/107. -/
theorem cell5_arrivals :
    iter 158 24921874 = 1 ∧ iter 107 224296865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24921874 ↔ P 224296865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24921874 ≠ iter k 224296865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 676: u = 99 + 676*128 = 86627, B = 49897234, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 49897234 = 1 ∧ iter 94 449075105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49897234 ↔ P 449075105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 889067. -/
theorem cell6_meet : iter 28 49897234 = iter 28 449075105 := by
  decide +kernel
/-- Cell 7 at j = 676: u = 35 + 676*256 = 173091, B = 99700498, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 99700498 = 1 ∧ iter 152 897304481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99700498 ↔ P 897304481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9981308. -/
theorem cell7_meet : iter 16 99700498 = iter 16 897304481 := by
  decide +kernel
/-- Cell 8 at j = 676: u = 419 + 676*512 = 346531, B = 199601938, arrivals 96/126. -/
theorem cell8_arrivals :
    iter 96 199601938 = 1 ∧ iter 126 1796417441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199601938 ↔ P 1796417441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 199601938 = iter 125 1796417441 := by
  decide +kernel
/-- Cell 9 at j = 676: u = 675 + 676*1024 = 692899, B = 399109906, arrivals 219/127. -/
theorem cell9_arrivals :
    iter 219 399109906 = 1 ∧ iter 127 3591989153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399109906 ↔ P 3591989153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 218, value 2. -/
theorem cell9_meet : iter 218 399109906 = iter 218 3591989153 := by
  decide +kernel
/-- Cell 10 at j = 676: u = 163 + 676*2048 = 1384611, B = 797536018, arrivals 155/220. -/
theorem cell10_arrivals :
    iter 155 797536018 = 1 ∧ iter 220 7177824161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797536018 ↔ P 7177824161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 797536018 ≠ iter k 7177824161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 676: u = 1187 + 676*4096 = 2770083, B = 1595567890, arrivals 129/129. -/
theorem cell11_arrivals :
    iter 129 1595567890 = 1 ∧ iter 129 14360111009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1595567890 ↔ P 14360111009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 25270886. -/
theorem cell11_meet : iter 25 1595567890 = iter 25 14360111009 := by
  decide +kernel
/-- Cell 12 at j = 676: u = 7331 + 676*8192 = 5545123, B = 3193990930, arrivals 130/157. -/
theorem cell12_arrivals :
    iter 130 3193990930 = 1 ∧ iter 157 28745918369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3193990930 ↔ P 28745918369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3193990930 ≠ iter k 28745918369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 676: u = 3235 + 676*16384 = 11078819, B = 6381399826, arrivals 177/199. -/
theorem cell13_arrivals :
    iter 177 6381399826 = 1 ∧ iter 199 57432598433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6381399826 ↔ P 57432598433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 6381399826 = iter 198 57432598433 := by
  decide +kernel
/-- Cell 14 at j = 676: u = 11427 + 676*32768 = 22162595, B = 12765654802, arrivals 159/373. -/
theorem cell14_arrivals :
    iter 159 12765654802 = 1 ∧ iter 373 114890893217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12765654802 ↔ P 114890893217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 372, value 2. -/
theorem cell14_meet : iter 372 12765654802 = iter 372 114890893217 := by
  decide +kernel
/-- Cell 16 at j = 676: u = 27811 + 676*131072 = 88632483, B = 51052310290, arrivals 180/310. -/
theorem cell16_arrivals :
    iter 180 51052310290 = 1 ∧ iter 310 459470792609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51052310290 ↔ P 459470792609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 309, value 2. -/
theorem cell16_meet : iter 309 51052310290 = iter 309 459470792609 := by
  decide +kernel
/-- Cell 17 at j = 676: u = 224419 + 676*262144 = 177433763, B = 102201847570, arrivals 135/135. -/
theorem cell17_arrivals :
    iter 135 102201847570 = 1 ∧ iter 135 919816628129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102201847570 ↔ P 919816628129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 911. -/
theorem cell17_meet : iter 106 102201847570 = iter 106 919816628129 := by
  decide +kernel
/-- Cell 18 at j = 676: u = 93347 + 676*524288 = 354512035, B = 204198932242, arrivals 120/120. -/
theorem cell18_arrivals :
    iter 120 204198932242 = 1 ∧ iter 120 1837790390177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204198932242 ↔ P 1837790390177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 7203215. -/
theorem cell18_meet : iter 56 204198932242 = iter 56 1837790390177 := by
  decide +kernel
/-- Cell 28 at j = 676: u = 409824419 + 676*452984832 = 306627570851, B = 176617480810258, arrivals 252/252. -/
theorem cell28_arrivals :
    iter 252 176617480810258 = 1 ∧ iter 252 1589557327292321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176617480810258 ↔ P 1589557327292321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 504651502145. -/
theorem cell28_meet : iter 56 176617480810258 = iter 56 1589557327292321 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 676: [0, 3, 5, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 778834 ≠ iter k 7009505 ∧
    iter k 6236434 ≠ iter k 56127905 ∧
    iter k 24921874 ≠ iter k 224296865 ∧
    iter k 797536018 ≠ iter k 7177824161 ∧
    iter k 3193990930 ≠ iter k 28745918369 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ676
