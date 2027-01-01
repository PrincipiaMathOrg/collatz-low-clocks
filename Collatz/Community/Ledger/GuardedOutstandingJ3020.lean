set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3020.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3020, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3020 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3020.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3020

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










/-- Cell 0 at j = 3020: u = 0 + 3020*2 = 6040, B = 3479122, arrivals 163/163. -/
theorem cell0_arrivals :
    iter 163 3479122 = 1 ∧ iter 163 31312097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3479122 ↔ P 31312097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 136037. -/
theorem cell0_meet : iter 76 3479122 = iter 76 31312097 := by
  decide +kernel
/-- Cell 1 at j = 3020: u = 1 + 3020*4 = 12081, B = 6958738, arrivals 107/137. -/
theorem cell1_arrivals :
    iter 107 6958738 = 1 ∧ iter 137 62628641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6958738 ↔ P 62628641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6958738 = iter 136 62628641 := by
  decide +kernel
/-- Cell 2 at j = 3020: u = 7 + 3020*8 = 24167, B = 13920274, arrivals 100/135. -/
theorem cell2_arrivals :
    iter 100 13920274 = 1 ∧ iter 135 125282465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13920274 ↔ P 125282465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13920274 ≠ iter k 125282465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3020: u = 11 + 3020*16 = 48331, B = 27838738, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27838738 = 1 ∧ iter 109 250548641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27838738 ↔ P 250548641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 38. -/
theorem cell3_meet : iter 94 27838738 = iter 94 250548641 := by
  decide +kernel
/-- Cell 4 at j = 3020: u = 19 + 3020*32 = 96659, B = 55675666, arrivals 148/124. -/
theorem cell4_arrivals :
    iter 148 55675666 = 1 ∧ iter 124 501080993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55675666 ↔ P 501080993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 55675666 = iter 147 501080993 := by
  decide +kernel
/-- Cell 5 at j = 3020: u = 3 + 3020*64 = 193283, B = 111331090, arrivals 122/149. -/
theorem cell5_arrivals :
    iter 122 111331090 = 1 ∧ iter 149 1001979809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111331090 ↔ P 1001979809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111331090 ≠ iter k 1001979809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3020: u = 99 + 3020*128 = 386659, B = 222715666, arrivals 112/139. -/
theorem cell6_arrivals :
    iter 112 222715666 = 1 ∧ iter 139 2004440993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222715666 ↔ P 2004440993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 222715666 ≠ iter k 2004440993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3020: u = 35 + 3020*256 = 773155, B = 445337362, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 445337362 = 1 ∧ iter 113 4008036257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445337362 ↔ P 4008036257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44584022. -/
theorem cell7_meet : iter 16 445337362 = iter 16 4008036257 := by
  decide +kernel
/-- Cell 8 at j = 3020: u = 419 + 3020*512 = 1546659, B = 890875666, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 890875666 = 1 ∧ iter 141 8017880993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890875666 ↔ P 8017880993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 10619. -/
theorem cell8_meet : iter 75 890875666 = iter 75 8017880993 := by
  decide +kernel
/-- Cell 9 at j = 3020: u = 675 + 3020*1024 = 3093155, B = 1781657362, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1781657362 = 1 ∧ iter 129 16034916257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1781657362 ↔ P 16034916257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 47618219. -/
theorem cell9_meet : iter 29 1781657362 = iter 29 16034916257 := by
  decide +kernel
/-- Cell 10 at j = 3020: u = 163 + 3020*2048 = 6185123, B = 3562630930, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 3562630930 = 1 ∧ iter 173 32063678369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3562630930 ↔ P 32063678369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 113, value 182. -/
theorem cell10_meet : iter 113 3562630930 = iter 113 32063678369 := by
  decide +kernel
/-- Cell 11 at j = 3020: u = 1187 + 3020*4096 = 12371107, B = 7125757714, arrivals 117/239. -/
theorem cell11_arrivals :
    iter 117 7125757714 = 1 ∧ iter 239 64131819425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7125757714 ↔ P 64131819425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 7125757714 = iter 238 64131819425 := by
  decide +kernel
/-- Cell 12 at j = 3020: u = 7331 + 3020*8192 = 24747171, B = 14254370578, arrivals 202/202. -/
theorem cell12_arrivals :
    iter 202 14254370578 = 1 ∧ iter 202 128289335201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14254370578 ↔ P 128289335201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 105, value 551711. -/
theorem cell12_meet : iter 105 14254370578 = iter 105 128289335201 := by
  decide +kernel
/-- Cell 13 at j = 3020: u = 3235 + 3020*16384 = 49482915, B = 28502159122, arrivals 103/149. -/
theorem cell13_arrivals :
    iter 103 28502159122 = 1 ∧ iter 149 256519432097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28502159122 ↔ P 256519432097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 28502159122 = iter 148 256519432097 := by
  decide +kernel
/-- Cell 14 at j = 3020: u = 11427 + 3020*32768 = 98970787, B = 57007173394, arrivals 120/204. -/
theorem cell14_arrivals :
    iter 120 57007173394 = 1 ∧ iter 204 513064560545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57007173394 ↔ P 513064560545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 57007173394 = iter 203 513064560545 := by
  decide +kernel
/-- Cell 16 at j = 3020: u = 27811 + 3020*131072 = 395865251, B = 228018384658, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 228018384658 = 1 ∧ iter 122 2052165461921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228018384658 ↔ P 2052165461921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 107125130. -/
theorem cell16_meet : iter 38 228018384658 = iter 38 2052165461921 := by
  decide +kernel
/-- Cell 17 at j = 3020: u = 224419 + 3020*262144 = 791899299, B = 456133996306, arrivals 150/226. -/
theorem cell17_arrivals :
    iter 150 456133996306 = 1 ∧ iter 226 4105205966753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456133996306 ↔ P 4105205966753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 456133996306 = iter 225 4105205966753 := by
  decide +kernel
/-- Cell 18 at j = 3020: u = 93347 + 3020*524288 = 1583443107, B = 912063229714, arrivals 173/135. -/
theorem cell18_arrivals :
    iter 173 912063229714 = 1 ∧ iter 135 8208569067425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912063229714 ↔ P 8208569067425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 912063229714 = iter 172 8208569067425 := by
  decide +kernel
/-- Cell 28 at j = 3020: u = 409824419 + 3020*452984832 = 1368424017059, B = 788212233826066, arrivals 159/213. -/
theorem cell28_arrivals :
    iter 159 788212233826066 = 1 ∧ iter 213 7093910104434593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788212233826066 ↔ P 7093910104434593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 788212233826066 = iter 212 7093910104434593 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3020: [2, 5, 6]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13920274 ≠ iter k 125282465 ∧
    iter k 111331090 ≠ iter k 1001979809 ∧
    iter k 222715666 ≠ iter k 2004440993 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k⟩

end GuardedOutstandingJ3020
