set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 248.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 248, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 248 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 248.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ248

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










/-- Cell 0 at j = 248: u = 0 + 248*2 = 496, B = 285778, arrivals 53/85. -/
theorem cell0_arrivals :
    iter 53 285778 = 1 ∧ iter 85 2572001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285778 ↔ P 2572001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 285778 = iter 84 2572001 := by
  decide +kernel
/-- Cell 1 at j = 248: u = 1 + 248*4 = 993, B = 572050, arrivals 54/54. -/
theorem cell1_arrivals :
    iter 54 572050 = 1 ∧ iter 54 5148449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572050 ↔ P 5148449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 11468. -/
theorem cell1_meet : iter 31 572050 = iter 31 5148449 := by
  decide +kernel
/-- Cell 2 at j = 248: u = 7 + 248*8 = 1991, B = 1146898, arrivals 87/266. -/
theorem cell2_arrivals :
    iter 87 1146898 = 1 ∧ iter 266 10322081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146898 ↔ P 10322081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1146898 ≠ iter k 10322081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 248: u = 11 + 248*16 = 3979, B = 2291986, arrivals 80/80. -/
theorem cell3_arrivals :
    iter 80 2291986 = 1 ∧ iter 80 20627873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2291986 ↔ P 20627873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 87221. -/
theorem cell3_meet : iter 38 2291986 = iter 38 20627873 := by
  decide +kernel
/-- Cell 4 at j = 248: u = 19 + 248*32 = 7955, B = 4582162, arrivals 89/165. -/
theorem cell4_arrivals :
    iter 89 4582162 = 1 ∧ iter 165 41239457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4582162 ↔ P 41239457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 4582162 = iter 164 41239457 := by
  decide +kernel
/-- Cell 5 at j = 248: u = 3 + 248*64 = 15875, B = 9144082, arrivals 155/147. -/
theorem cell5_arrivals :
    iter 155 9144082 = 1 ∧ iter 147 82296737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9144082 ↔ P 82296737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 9144082 = iter 154 82296737 := by
  decide +kernel
/-- Cell 6 at j = 248: u = 99 + 248*128 = 31843, B = 18341650, arrivals 148/205. -/
theorem cell6_arrivals :
    iter 148 18341650 = 1 ∧ iter 205 165074849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18341650 ↔ P 165074849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 18341650 ≠ iter k 165074849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 248: u = 35 + 248*256 = 63523, B = 36589330, arrivals 60/60. -/
theorem cell7_arrivals :
    iter 60 36589330 = 1 ∧ iter 60 329303969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36589330 ↔ P 329303969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3663065. -/
theorem cell7_meet : iter 16 36589330 = iter 16 329303969 := by
  decide +kernel
/-- Cell 8 at j = 248: u = 419 + 248*512 = 127395, B = 73379602, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 73379602 = 1 ∧ iter 96 660416417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73379602 ↔ P 660416417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 5509685. -/
theorem cell8_meet : iter 18 73379602 = iter 18 660416417 := by
  decide +kernel
/-- Cell 9 at j = 248: u = 675 + 248*1024 = 254627, B = 146665234, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 146665234 = 1 ∧ iter 94 1319987105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146665234 ↔ P 1319987105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 4409903. -/
theorem cell9_meet : iter 32 146665234 = iter 32 1319987105 := by
  decide +kernel
/-- Cell 10 at j = 248: u = 163 + 248*2048 = 508067, B = 292646674, arrivals 63/133. -/
theorem cell10_arrivals :
    iter 63 292646674 = 1 ∧ iter 133 2633820065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292646674 ↔ P 2633820065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 292646674 = iter 132 2633820065 := by
  decide +kernel
/-- Cell 11 at j = 248: u = 1187 + 248*4096 = 1016995, B = 585789202, arrivals 96/134. -/
theorem cell11_arrivals :
    iter 96 585789202 = 1 ∧ iter 134 5272102817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585789202 ↔ P 5272102817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 585789202 = iter 133 5272102817 := by
  decide +kernel
/-- Cell 12 at j = 248: u = 7331 + 248*8192 = 2038947, B = 1174433554, arrivals 135/135. -/
theorem cell12_arrivals :
    iter 135 1174433554 = 1 ∧ iter 135 10569901985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174433554 ↔ P 10569901985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 87, value 605396. -/
theorem cell12_meet : iter 87 1174433554 = iter 87 10569901985 := by
  decide +kernel
/-- Cell 13 at j = 248: u = 3235 + 248*16384 = 4066467, B = 2342285074, arrivals 98/166. -/
theorem cell13_arrivals :
    iter 98 2342285074 = 1 ∧ iter 166 21080565665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2342285074 ↔ P 21080565665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 2342285074 = iter 165 21080565665 := by
  decide +kernel
/-- Cell 14 at j = 248: u = 11427 + 248*32768 = 8137891, B = 4687425298, arrivals 129/137. -/
theorem cell14_arrivals :
    iter 129 4687425298 = 1 ∧ iter 137 42186827681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4687425298 ↔ P 42186827681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 136, value 2. -/
theorem cell14_meet : iter 136 4687425298 = iter 136 42186827681 := by
  decide +kernel
/-- Cell 16 at j = 248: u = 27811 + 248*131072 = 32533667, B = 18739392274, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 18739392274 = 1 ∧ iter 177 168654530465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18739392274 ↔ P 168654530465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 4952216. -/
theorem cell16_meet : iter 42 18739392274 = iter 42 168654530465 := by
  decide +kernel
/-- Cell 17 at j = 248: u = 224419 + 248*262144 = 65236131, B = 37576011538, arrivals 159/167. -/
theorem cell17_arrivals :
    iter 159 37576011538 = 1 ∧ iter 167 338184103841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37576011538 ↔ P 338184103841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 37576011538 = iter 166 338184103841 := by
  decide +kernel
/-- Cell 18 at j = 248: u = 93347 + 248*524288 = 130116771, B = 74947260178, arrivals 198/171. -/
theorem cell18_arrivals :
    iter 198 74947260178 = 1 ∧ iter 171 674525341601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74947260178 ↔ P 674525341601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 74947260178 ≠ iter k 674525341601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 248: u = 409824419 + 248*452984832 = 112750062755, B = 64944036146962, arrivals 211/249. -/
theorem cell28_arrivals :
    iter 211 64944036146962 = 1 ∧ iter 249 584496325322657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64944036146962 ↔ P 584496325322657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 64944036146962 = iter 248 584496325322657 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 248: [2, 6, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1146898 ≠ iter k 10322081 ∧
    iter k 18341650 ≠ iter k 165074849 ∧
    iter k 74947260178 ≠ iter k 674525341601 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ248
