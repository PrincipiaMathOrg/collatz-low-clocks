set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3853.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3853, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3853 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3853.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3853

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










/-- Cell 0 at j = 3853: u = 0 + 3853*2 = 7706, B = 4438738, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4438738 = 1 ∧ iter 138 39948641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4438738 ↔ P 39948641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 3341. -/
theorem cell0_meet : iter 50 4438738 = iter 50 39948641 := by
  decide +kernel
/-- Cell 1 at j = 3853: u = 1 + 3853*4 = 15413, B = 8877970, arrivals 96/112. -/
theorem cell1_arrivals :
    iter 96 8877970 = 1 ∧ iter 112 79901729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8877970 ↔ P 79901729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 8877970 = iter 111 79901729 := by
  decide +kernel
/-- Cell 2 at j = 3853: u = 7 + 3853*8 = 30831, B = 17758738, arrivals 97/186. -/
theorem cell2_arrivals :
    iter 97 17758738 = 1 ∧ iter 186 159828641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17758738 ↔ P 159828641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17758738 ≠ iter k 159828641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3853: u = 11 + 3853*16 = 61659, B = 35515666, arrivals 187/98. -/
theorem cell3_arrivals :
    iter 187 35515666 = 1 ∧ iter 98 319640993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35515666 ↔ P 319640993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35515666 ≠ iter k 319640993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3853: u = 19 + 3853*32 = 123315, B = 71029522, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 71029522 = 1 ∧ iter 99 639265697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71029522 ↔ P 639265697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 81, value 1073. -/
theorem cell4_meet : iter 81 71029522 = iter 81 639265697 := by
  decide +kernel
/-- Cell 5 at j = 3853: u = 3 + 3853*64 = 246595, B = 142038802, arrivals 151/170. -/
theorem cell5_arrivals :
    iter 151 142038802 = 1 ∧ iter 170 1278349217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142038802 ↔ P 1278349217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142038802 ≠ iter k 1278349217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3853: u = 99 + 3853*128 = 493283, B = 284131090, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 284131090 = 1 ∧ iter 190 2557179809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284131090 ↔ P 2557179809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 4070. -/
theorem cell6_meet : iter 89 284131090 = iter 89 2557179809 := by
  decide +kernel
/-- Cell 7 at j = 3853: u = 35 + 3853*256 = 986403, B = 568168210, arrivals 137/102. -/
theorem cell7_arrivals :
    iter 137 568168210 = 1 ∧ iter 102 5113513889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568168210 ↔ P 5113513889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 568168210 ≠ iter k 5113513889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3853: u = 419 + 3853*512 = 1973155, B = 1136537362, arrivals 103/119. -/
theorem cell8_arrivals :
    iter 103 1136537362 = 1 ∧ iter 119 10228836257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136537362 ↔ P 10228836257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 2. -/
theorem cell8_meet : iter 118 1136537362 = iter 118 10228836257 := by
  decide +kernel
/-- Cell 9 at j = 3853: u = 675 + 3853*1024 = 3946147, B = 2272980754, arrivals 147/174. -/
theorem cell9_arrivals :
    iter 147 2272980754 = 1 ∧ iter 174 20456826785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2272980754 ↔ P 20456826785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2272980754 ≠ iter k 20456826785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3853: u = 163 + 3853*2048 = 7891107, B = 4545277714, arrivals 156/194. -/
theorem cell10_arrivals :
    iter 156 4545277714 = 1 ∧ iter 194 40907499425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4545277714 ↔ P 40907499425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4545277714 = iter 193 40907499425 := by
  decide +kernel
/-- Cell 11 at j = 3853: u = 1187 + 3853*4096 = 15783075, B = 9091051282, arrivals 317/195. -/
theorem cell11_arrivals :
    iter 317 9091051282 = 1 ∧ iter 195 81819461537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9091051282 ↔ P 81819461537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 316, value 2. -/
theorem cell11_meet : iter 316 9091051282 = iter 316 81819461537 := by
  decide +kernel
/-- Cell 12 at j = 3853: u = 7331 + 3853*8192 = 31571107, B = 18184957714, arrivals 107/207. -/
theorem cell12_arrivals :
    iter 107 18184957714 = 1 ∧ iter 207 163664619425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18184957714 ↔ P 163664619425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 18184957714 = iter 206 163664619425 := by
  decide +kernel
/-- Cell 13 at j = 3853: u = 3235 + 3853*16384 = 63130787, B = 36363333394, arrivals 197/143. -/
theorem cell13_arrivals :
    iter 197 36363333394 = 1 ∧ iter 143 327270000545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36363333394 ↔ P 327270000545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 36363333394 = iter 196 327270000545 := by
  decide +kernel
/-- Cell 14 at j = 3853: u = 11427 + 3853*32768 = 126266531, B = 72729521938, arrivals 109/179. -/
theorem cell14_arrivals :
    iter 109 72729521938 = 1 ∧ iter 179 654565697441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72729521938 ↔ P 654565697441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 72729521938 = iter 178 654565697441 := by
  decide +kernel
/-- Cell 16 at j = 3853: u = 27811 + 3853*131072 = 505048227, B = 290907778834, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 290907778834 = 1 ∧ iter 181 2618170009505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290907778834 ↔ P 2618170009505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 8541947. -/
theorem cell16_meet : iter 42 290907778834 = iter 42 2618170009505 := by
  decide +kernel
/-- Cell 17 at j = 3853: u = 224419 + 3853*262144 = 1010265251, B = 581912784658, arrivals 212/128. -/
theorem cell17_arrivals :
    iter 212 581912784658 = 1 ∧ iter 128 5237215061921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581912784658 ↔ P 5237215061921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 581912784658 = iter 211 5237215061921 := by
  decide +kernel
/-- Cell 18 at j = 3853: u = 93347 + 3853*524288 = 2020175011, B = 1163620806418, arrivals 164/305. -/
theorem cell18_arrivals :
    iter 164 1163620806418 = 1 ∧ iter 305 10472587257761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163620806418 ↔ P 10472587257761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1163620806418 ≠ iter k 10472587257761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3853: u = 409824419 + 3853*452984832 = 1745760382115, B = 1005557980098322, arrivals 218/188. -/
theorem cell28_arrivals :
    iter 218 1005557980098322 = 1 ∧ iter 188 9050021820884897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005557980098322 ↔ P 9050021820884897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 1005557980098322 = iter 217 9050021820884897 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3853: [2, 3, 5, 7, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17758738 ≠ iter k 159828641 ∧
    iter k 35515666 ≠ iter k 319640993 ∧
    iter k 142038802 ≠ iter k 1278349217 ∧
    iter k 568168210 ≠ iter k 5113513889 ∧
    iter k 2272980754 ≠ iter k 20456826785 ∧
    iter k 1163620806418 ≠ iter k 10472587257761 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3853
