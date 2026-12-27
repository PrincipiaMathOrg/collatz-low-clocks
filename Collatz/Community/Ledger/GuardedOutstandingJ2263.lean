set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2263.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2263, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2263 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2263.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2263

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










/-- Cell 0 at j = 2263: u = 0 + 2263*2 = 4526, B = 2607058, arrivals 150/150. -/
theorem cell0_arrivals :
    iter 150 2607058 = 1 ∧ iter 150 23463521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2607058 ↔ P 23463521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 880877. -/
theorem cell0_meet : iter 19 2607058 = iter 19 23463521 := by
  decide +kernel
/-- Cell 1 at j = 2263: u = 1 + 2263*4 = 9053, B = 5214610, arrivals 67/105. -/
theorem cell1_arrivals :
    iter 67 5214610 = 1 ∧ iter 105 46931489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5214610 ↔ P 46931489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5214610 = iter 104 46931489 := by
  decide +kernel
/-- Cell 2 at j = 2263: u = 7 + 2263*8 = 18111, B = 10432018, arrivals 201/201. -/
theorem cell2_arrivals :
    iter 201 10432018 = 1 ∧ iter 201 93888161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10432018 ↔ P 93888161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 14291498. -/
theorem cell2_meet : iter 36 10432018 = iter 36 93888161 := by
  decide +kernel
/-- Cell 3 at j = 2263: u = 11 + 2263*16 = 36219, B = 20862226, arrivals 134/137. -/
theorem cell3_arrivals :
    iter 134 20862226 = 1 ∧ iter 137 187760033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20862226 ↔ P 187760033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20862226 ≠ iter k 187760033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2263: u = 19 + 2263*32 = 72435, B = 41722642, arrivals 70/92. -/
theorem cell4_arrivals :
    iter 70 41722642 = 1 ∧ iter 92 375503777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41722642 ↔ P 375503777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 41722642 = iter 91 375503777 := by
  decide +kernel
/-- Cell 5 at j = 2263: u = 3 + 2263*64 = 144835, B = 83425042, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 83425042 = 1 ∧ iter 109 750825377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83425042 ↔ P 750825377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 13378169. -/
theorem cell5_meet : iter 28 83425042 = iter 28 750825377 := by
  decide +kernel
/-- Cell 6 at j = 2263: u = 99 + 2263*128 = 289763, B = 166903570, arrivals 213/140. -/
theorem cell6_arrivals :
    iter 213 166903570 = 1 ∧ iter 140 1502132129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166903570 ↔ P 1502132129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166903570 ≠ iter k 1502132129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2263: u = 35 + 2263*256 = 579363, B = 333713170, arrivals 157/195. -/
theorem cell7_arrivals :
    iter 157 333713170 = 1 ∧ iter 195 3003418529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333713170 ↔ P 3003418529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 194, value 2. -/
theorem cell7_meet : iter 194 333713170 = iter 194 3003418529 := by
  decide +kernel
/-- Cell 8 at j = 2263: u = 419 + 2263*512 = 1159075, B = 667627282, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 667627282 = 1 ∧ iter 96 6008645537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667627282 ↔ P 6008645537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 40, value 235244. -/
theorem cell8_meet : iter 40 667627282 = iter 40 6008645537 := by
  decide +kernel
/-- Cell 9 at j = 2263: u = 675 + 2263*1024 = 2317987, B = 1335160594, arrivals 143/113. -/
theorem cell9_arrivals :
    iter 143 1335160594 = 1 ∧ iter 113 12016445345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1335160594 ↔ P 12016445345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1335160594 = iter 142 12016445345 := by
  decide +kernel
/-- Cell 10 at j = 2263: u = 163 + 2263*2048 = 4634787, B = 2669637394, arrivals 217/114. -/
theorem cell10_arrivals :
    iter 217 2669637394 = 1 ∧ iter 114 24026736545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2669637394 ↔ P 24026736545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2669637394 ≠ iter k 24026736545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2263: u = 1187 + 2263*4096 = 9270435, B = 5339770642, arrivals 145/172. -/
theorem cell11_arrivals :
    iter 145 5339770642 = 1 ∧ iter 172 48057935777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5339770642 ↔ P 48057935777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5339770642 ≠ iter k 48057935777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2263: u = 7331 + 2263*8192 = 18545827, B = 10682396434, arrivals 219/173. -/
theorem cell12_arrivals :
    iter 219 10682396434 = 1 ∧ iter 173 96141567905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10682396434 ↔ P 96141567905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10682396434 = iter 218 96141567905 := by
  decide +kernel
/-- Cell 13 at j = 2263: u = 3235 + 2263*16384 = 37080227, B = 21358210834, arrivals 117/220. -/
theorem cell13_arrivals :
    iter 117 21358210834 = 1 ∧ iter 220 192223897505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21358210834 ↔ P 192223897505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21358210834 ≠ iter k 192223897505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2263: u = 11427 + 2263*32768 = 74165411, B = 42719276818, arrivals 175/213. -/
theorem cell14_arrivals :
    iter 175 42719276818 = 1 ∧ iter 213 384473491361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42719276818 ↔ P 384473491361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 42719276818 = iter 212 384473491361 := by
  decide +kernel
/-- Cell 16 at j = 2263: u = 27811 + 2263*131072 = 296643747, B = 170866798354, arrivals 150/204. -/
theorem cell16_arrivals :
    iter 150 170866798354 = 1 ∧ iter 204 1537801185185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170866798354 ↔ P 1537801185185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 170866798354 = iter 203 1537801185185 := by
  decide +kernel
/-- Cell 17 at j = 2263: u = 224419 + 2263*262144 = 593456291, B = 341830823698, arrivals 151/151. -/
theorem cell17_arrivals :
    iter 151 341830823698 = 1 ∧ iter 151 3076477413281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341830823698 ↔ P 3076477413281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 1154. -/
theorem cell17_meet : iter 128 341830823698 = iter 128 3076477413281 := by
  decide +kernel
/-- Cell 18 at j = 2263: u = 93347 + 2263*524288 = 1186557091, B = 683456884498, arrivals 179/168. -/
theorem cell18_arrivals :
    iter 179 683456884498 = 1 ∧ iter 168 6151111960481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683456884498 ↔ P 6151111960481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 683456884498 ≠ iter k 6151111960481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2263: u = 409824419 + 2263*452984832 = 1025514499235, B = 590696351559442, arrivals 173/173. -/
theorem cell28_arrivals :
    iter 173 590696351559442 = 1 ∧ iter 173 5316267164034977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590696351559442 ↔ P 5316267164034977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 138757283138. -/
theorem cell28_meet : iter 39 590696351559442 = iter 39 5316267164034977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2263: [3, 6, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20862226 ≠ iter k 187760033 ∧
    iter k 166903570 ≠ iter k 1502132129 ∧
    iter k 2669637394 ≠ iter k 24026736545 ∧
    iter k 5339770642 ≠ iter k 48057935777 ∧
    iter k 21358210834 ≠ iter k 192223897505 ∧
    iter k 683456884498 ≠ iter k 6151111960481 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2263
