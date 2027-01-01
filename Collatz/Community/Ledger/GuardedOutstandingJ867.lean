set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 867.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 867, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 867 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 867.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ867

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










/-- Cell 0 at j = 867: u = 0 + 867*2 = 1734, B = 998866, arrivals 101/166. -/
theorem cell0_arrivals :
    iter 101 998866 = 1 ∧ iter 166 8989793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998866 ↔ P 8989793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 998866 ≠ iter k 8989793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 867: u = 1 + 867*4 = 3469, B = 1998226, arrivals 94/148. -/
theorem cell1_arrivals :
    iter 94 1998226 = 1 ∧ iter 148 17984033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1998226 ↔ P 17984033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 1998226 = iter 147 17984033 := by
  decide +kernel
/-- Cell 2 at j = 867: u = 7 + 867*8 = 6943, B = 3999250, arrivals 79/149. -/
theorem cell2_arrivals :
    iter 79 3999250 = 1 ∧ iter 149 35993249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3999250 ↔ P 35993249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 3999250 = iter 148 35993249 := by
  decide +kernel
/-- Cell 3 at j = 867: u = 11 + 867*16 = 13883, B = 7996690, arrivals 112/188. -/
theorem cell3_arrivals :
    iter 112 7996690 = 1 ∧ iter 188 71970209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7996690 ↔ P 71970209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 7996690 = iter 187 71970209 := by
  decide +kernel
/-- Cell 4 at j = 867: u = 19 + 867*32 = 27763, B = 15991570, arrivals 170/97. -/
theorem cell4_arrivals :
    iter 170 15991570 = 1 ∧ iter 97 143924129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15991570 ↔ P 143924129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15991570 ≠ iter k 143924129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 867: u = 3 + 867*64 = 55491, B = 31962898, arrivals 106/190. -/
theorem cell5_arrivals :
    iter 106 31962898 = 1 ∧ iter 190 287666081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31962898 ↔ P 287666081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 31962898 = iter 189 287666081 := by
  decide +kernel
/-- Cell 6 at j = 867: u = 99 + 867*128 = 111075, B = 63979282, arrivals 153/115. -/
theorem cell6_arrivals :
    iter 153 63979282 = 1 ∧ iter 115 575813537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63979282 ↔ P 575813537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 152, value 2. -/
theorem cell6_meet : iter 152 63979282 = iter 152 575813537 := by
  decide +kernel
/-- Cell 7 at j = 867: u = 35 + 867*256 = 221987, B = 127864594, arrivals 257/84. -/
theorem cell7_arrivals :
    iter 257 127864594 = 1 ∧ iter 84 1150781345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127864594 ↔ P 1150781345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 127864594 ≠ iter k 1150781345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 867: u = 419 + 867*512 = 444323, B = 255930130, arrivals 174/117. -/
theorem cell8_arrivals :
    iter 174 255930130 = 1 ∧ iter 117 2303371169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255930130 ↔ P 2303371169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 255930130 ≠ iter k 2303371169 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 867: u = 675 + 867*1024 = 888483, B = 511766290, arrivals 156/86. -/
theorem cell9_arrivals :
    iter 156 511766290 = 1 ∧ iter 86 4605896609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511766290 ↔ P 4605896609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 511766290 = iter 155 4605896609 := by
  decide +kernel
/-- Cell 10 at j = 867: u = 163 + 867*2048 = 1775779, B = 1022848786, arrivals 195/149. -/
theorem cell10_arrivals :
    iter 195 1022848786 = 1 ∧ iter 149 9205639073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022848786 ↔ P 9205639073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 1022848786 = iter 194 9205639073 := by
  decide +kernel
/-- Cell 11 at j = 867: u = 1187 + 867*4096 = 3552419, B = 2046193426, arrivals 120/139. -/
theorem cell11_arrivals :
    iter 120 2046193426 = 1 ∧ iter 139 18415740833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2046193426 ↔ P 18415740833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2046193426 ≠ iter k 18415740833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 867: u = 7331 + 867*8192 = 7109795, B = 4095242002, arrivals 140/140. -/
theorem cell12_arrivals :
    iter 140 4095242002 = 1 ∧ iter 140 36857178017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4095242002 ↔ P 36857178017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 48, value 12327392. -/
theorem cell12_meet : iter 48 4095242002 = iter 48 36857178017 := by
  decide +kernel
/-- Cell 13 at j = 867: u = 3235 + 867*16384 = 14208163, B = 8183901970, arrivals 122/190. -/
theorem cell13_arrivals :
    iter 122 8183901970 = 1 ∧ iter 190 73655117729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8183901970 ↔ P 73655117729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 8183901970 = iter 189 73655117729 := by
  decide +kernel
/-- Cell 14 at j = 867: u = 11427 + 867*32768 = 28421283, B = 16370659090, arrivals 207/142. -/
theorem cell14_arrivals :
    iter 207 16370659090 = 1 ∧ iter 142 147335931809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16370659090 ↔ P 147335931809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16370659090 ≠ iter k 147335931809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 867: u = 27811 + 867*131072 = 113667235, B = 65472327442, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 65472327442 = 1 ∧ iter 163 589250946977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65472327442 ↔ P 589250946977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 194430422. -/
theorem cell16_meet : iter 29 65472327442 = iter 29 589250946977 := by
  decide +kernel
/-- Cell 17 at j = 867: u = 224419 + 867*262144 = 227503267, B = 131041881874, arrivals 202/145. -/
theorem cell17_arrivals :
    iter 202 131041881874 = 1 ∧ iter 145 1179376936865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131041881874 ↔ P 1179376936865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 131041881874 ≠ iter k 1179376936865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 867: u = 93347 + 867*524288 = 454651043, B = 261879000850, arrivals 138/268. -/
theorem cell18_arrivals :
    iter 138 261879000850 = 1 ∧ iter 268 2356911007649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261879000850 ↔ P 2356911007649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 267, value 2. -/
theorem cell18_meet : iter 267 261879000850 = iter 267 2356911007649 := by
  decide +kernel
/-- Cell 28 at j = 867: u = 409824419 + 867*452984832 = 393147673763, B = 226453060087570, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 226453060087570 = 1 ∧ iter 170 2038077540788129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226453060087570 ↔ P 2038077540788129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 29619479. -/
theorem cell28_meet : iter 72 226453060087570 = iter 72 2038077540788129 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 867: [0, 4, 7, 8, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 998866 ≠ iter k 8989793 ∧
    iter k 15991570 ≠ iter k 143924129 ∧
    iter k 127864594 ≠ iter k 1150781345 ∧
    iter k 255930130 ≠ iter k 2303371169 ∧
    iter k 2046193426 ≠ iter k 18415740833 ∧
    iter k 16370659090 ≠ iter k 147335931809 ∧
    iter k 131041881874 ≠ iter k 1179376936865 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ867
