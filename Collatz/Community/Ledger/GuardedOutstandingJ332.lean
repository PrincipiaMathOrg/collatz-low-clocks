set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 332.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 332, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 332 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 332.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ332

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










/-- Cell 0 at j = 332: u = 0 + 332*2 = 664, B = 382546, arrivals 71/163. -/
theorem cell0_arrivals :
    iter 71 382546 = 1 ∧ iter 163 3442913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382546 ↔ P 3442913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 382546 = iter 162 3442913 := by
  decide +kernel
/-- Cell 1 at j = 332: u = 1 + 332*4 = 1329, B = 765586, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 765586 = 1 ∧ iter 107 6890273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765586 ↔ P 6890273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 765586 = iter 106 6890273 := by
  decide +kernel
/-- Cell 2 at j = 332: u = 7 + 332*8 = 2663, B = 1533970, arrivals 70/146. -/
theorem cell2_arrivals :
    iter 70 1533970 = 1 ∧ iter 146 13805729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1533970 ↔ P 13805729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 1533970 = iter 145 13805729 := by
  decide +kernel
/-- Cell 3 at j = 332: u = 11 + 332*16 = 5323, B = 3066130, arrivals 185/147. -/
theorem cell3_arrivals :
    iter 185 3066130 = 1 ∧ iter 147 27595169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3066130 ↔ P 27595169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 3066130 = iter 184 27595169 := by
  decide +kernel
/-- Cell 4 at j = 332: u = 19 + 332*32 = 10643, B = 6130450, arrivals 148/75. -/
theorem cell4_arrivals :
    iter 148 6130450 = 1 ∧ iter 75 55174049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6130450 ↔ P 55174049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6130450 ≠ iter k 55174049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 332: u = 3 + 332*64 = 21251, B = 12240658, arrivals 130/122. -/
theorem cell5_arrivals :
    iter 130 12240658 = 1 ∧ iter 122 110165921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12240658 ↔ P 110165921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 12240658 = iter 129 110165921 := by
  decide +kernel
/-- Cell 6 at j = 332: u = 99 + 332*128 = 42595, B = 24534802, arrivals 112/93. -/
theorem cell6_arrivals :
    iter 112 24534802 = 1 ∧ iter 93 220813217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24534802 ↔ P 220813217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 24534802 ≠ iter k 220813217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 332: u = 35 + 332*256 = 85027, B = 48975634, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 48975634 = 1 ∧ iter 159 440780705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48975634 ↔ P 440780705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4903094. -/
theorem cell7_meet : iter 16 48975634 = iter 16 440780705 := by
  decide +kernel
/-- Cell 8 at j = 332: u = 419 + 332*512 = 170403, B = 98152210, arrivals 106/76. -/
theorem cell8_arrivals :
    iter 106 98152210 = 1 ∧ iter 76 883369889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98152210 ↔ P 883369889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 2. -/
theorem cell8_meet : iter 105 98152210 = iter 105 883369889 := by
  decide +kernel
/-- Cell 9 at j = 332: u = 675 + 332*1024 = 340643, B = 196210450, arrivals 69/191. -/
theorem cell9_arrivals :
    iter 69 196210450 = 1 ∧ iter 191 1765894049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196210450 ↔ P 1765894049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 196210450 = iter 190 1765894049 := by
  decide +kernel
/-- Cell 10 at j = 332: u = 163 + 332*2048 = 680099, B = 391737106, arrivals 127/135. -/
theorem cell10_arrivals :
    iter 127 391737106 = 1 ∧ iter 135 3525633953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391737106 ↔ P 3525633953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 391737106 = iter 134 3525633953 := by
  decide +kernel
/-- Cell 11 at j = 332: u = 1187 + 332*4096 = 1361059, B = 783970066, arrivals 90/136. -/
theorem cell11_arrivals :
    iter 90 783970066 = 1 ∧ iter 136 7055730593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783970066 ↔ P 7055730593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 783970066 = iter 135 7055730593 := by
  decide +kernel
/-- Cell 12 at j = 332: u = 7331 + 332*8192 = 2727075, B = 1570795282, arrivals 110/118. -/
theorem cell12_arrivals :
    iter 110 1570795282 = 1 ∧ iter 118 14137157537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1570795282 ↔ P 14137157537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 1570795282 = iter 117 14137157537 := by
  decide +kernel
/-- Cell 13 at j = 332: u = 3235 + 332*16384 = 5442723, B = 3135008530, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 3135008530 = 1 ∧ iter 157 28215076769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3135008530 ↔ P 28215076769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 100, value 5327. -/
theorem cell13_meet : iter 100 3135008530 = iter 100 28215076769 := by
  decide +kernel
/-- Cell 14 at j = 332: u = 11427 + 332*32768 = 10890403, B = 6272872210, arrivals 234/204. -/
theorem cell14_arrivals :
    iter 234 6272872210 = 1 ∧ iter 204 56455849889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6272872210 ↔ P 56455849889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 6272872210 = iter 233 56455849889 := by
  decide +kernel
/-- Cell 16 at j = 332: u = 27811 + 332*131072 = 43543715, B = 25081179922, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 25081179922 = 1 ∧ iter 122 225730619297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25081179922 ↔ P 225730619297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 7382. -/
theorem cell16_meet : iter 74 25081179922 = iter 74 225730619297 := by
  decide +kernel
/-- Cell 17 at j = 332: u = 224419 + 332*262144 = 87256227, B = 50259586834, arrivals 115/264. -/
theorem cell17_arrivals :
    iter 115 50259586834 = 1 ∧ iter 264 452336281505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50259586834 ↔ P 452336281505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 50259586834 ≠ iter k 452336281505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 332: u = 93347 + 332*524288 = 174156963, B = 100314410770, arrivals 162/143. -/
theorem cell18_arrivals :
    iter 162 100314410770 = 1 ∧ iter 143 902829696929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100314410770 ↔ P 902829696929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 100314410770 ≠ iter k 902829696929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 332: u = 409824419 + 332*452984832 = 150800788643, B = 86861254258450, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 86861254258450 = 1 ∧ iter 270 781751288326049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86861254258450 ↔ P 781751288326049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 62047457372. -/
theorem cell28_meet : iter 58 86861254258450 = iter 58 781751288326049 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 332: [4, 6, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6130450 ≠ iter k 55174049 ∧
    iter k 24534802 ≠ iter k 220813217 ∧
    iter k 50259586834 ≠ iter k 452336281505 ∧
    iter k 100314410770 ≠ iter k 902829696929 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ332
