set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 289.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 289, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 289 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 289.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ289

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










/-- Cell 0 at j = 289: u = 0 + 289*2 = 578, B = 333010, arrivals 93/120. -/
theorem cell0_arrivals :
    iter 93 333010 = 1 ∧ iter 120 2997089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333010 ↔ P 2997089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 333010 ≠ iter k 2997089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 289: u = 1 + 289*4 = 1157, B = 666514, arrivals 102/113. -/
theorem cell1_arrivals :
    iter 102 666514 = 1 ∧ iter 113 5998625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666514 ↔ P 5998625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 666514 ≠ iter k 5998625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 289: u = 7 + 289*8 = 2319, B = 1335826, arrivals 65/79. -/
theorem cell2_arrivals :
    iter 65 1335826 = 1 ∧ iter 79 12022433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1335826 ↔ P 12022433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 2. -/
theorem cell2_meet : iter 78 1335826 = iter 78 12022433 := by
  decide +kernel
/-- Cell 3 at j = 289: u = 11 + 289*16 = 4635, B = 2669842, arrivals 169/169. -/
theorem cell3_arrivals :
    iter 169 2669842 = 1 ∧ iter 169 24028577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2669842 ↔ P 24028577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 428141. -/
theorem cell3_meet : iter 28 2669842 = iter 28 24028577 := by
  decide +kernel
/-- Cell 4 at j = 289: u = 19 + 289*32 = 9267, B = 5337874, arrivals 70/70. -/
theorem cell4_arrivals :
    iter 70 5337874 = 1 ∧ iter 70 48040865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5337874 ↔ P 48040865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 169085. -/
theorem cell4_meet : iter 24 5337874 = iter 24 48040865 := by
  decide +kernel
/-- Cell 5 at j = 289: u = 3 + 289*64 = 18499, B = 10655506, arrivals 60/144. -/
theorem cell5_arrivals :
    iter 60 10655506 = 1 ∧ iter 144 95899553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10655506 ↔ P 95899553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 10655506 = iter 143 95899553 := by
  decide +kernel
/-- Cell 6 at j = 289: u = 99 + 289*128 = 37091, B = 21364498, arrivals 134/180. -/
theorem cell6_arrivals :
    iter 134 21364498 = 1 ∧ iter 180 192280481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21364498 ↔ P 192280481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 21364498 = iter 179 192280481 := by
  decide +kernel
/-- Cell 7 at j = 289: u = 35 + 289*256 = 74019, B = 42635026, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 42635026 = 1 ∧ iter 100 383715233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42635026 ↔ P 383715233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 6402476. -/
theorem cell7_meet : iter 17 42635026 = iter 17 383715233 := by
  decide +kernel
/-- Cell 8 at j = 289: u = 419 + 289*512 = 148387, B = 85470994, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 85470994 = 1 ∧ iter 174 769238945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85470994 ↔ P 769238945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 10829639. -/
theorem cell8_meet : iter 22 85470994 = iter 22 769238945 := by
  decide +kernel
/-- Cell 9 at j = 289: u = 675 + 289*1024 = 296611, B = 170848018, arrivals 72/86. -/
theorem cell9_arrivals :
    iter 72 170848018 = 1 ∧ iter 86 1537632161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170848018 ↔ P 1537632161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 2. -/
theorem cell9_meet : iter 85 170848018 = iter 85 1537632161 := by
  decide +kernel
/-- Cell 10 at j = 289: u = 163 + 289*2048 = 592035, B = 341012242, arrivals 87/195. -/
theorem cell10_arrivals :
    iter 87 341012242 = 1 ∧ iter 195 3069110177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341012242 ↔ P 3069110177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 341012242 = iter 194 3069110177 := by
  decide +kernel
/-- Cell 11 at j = 289: u = 1187 + 289*4096 = 1184931, B = 682520338, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 682520338 = 1 ∧ iter 172 6142683041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682520338 ↔ P 6142683041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 1442945. -/
theorem cell11_meet : iter 39 682520338 = iter 39 6142683041 := by
  decide +kernel
/-- Cell 12 at j = 289: u = 7331 + 289*8192 = 2374819, B = 1367895826, arrivals 75/186. -/
theorem cell12_arrivals :
    iter 75 1367895826 = 1 ∧ iter 186 12311062433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1367895826 ↔ P 12311062433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1367895826 ≠ iter k 12311062433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 289: u = 3235 + 289*16384 = 4738211, B = 2729209618, arrivals 160/141. -/
theorem cell13_arrivals :
    iter 160 2729209618 = 1 ∧ iter 141 24562886561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2729209618 ↔ P 24562886561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2729209618 ≠ iter k 24562886561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 289: u = 11427 + 289*32768 = 9481379, B = 5461274386, arrivals 180/191. -/
theorem cell14_arrivals :
    iter 180 5461274386 = 1 ∧ iter 191 49151469473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5461274386 ↔ P 49151469473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5461274386 ≠ iter k 49151469473 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 289: u = 27811 + 289*131072 = 37907619, B = 21834788626, arrivals 93/163. -/
theorem cell16_arrivals :
    iter 93 21834788626 = 1 ∧ iter 163 196513097633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21834788626 ↔ P 196513097633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 21834788626 = iter 162 196513097633 := by
  decide +kernel
/-- Cell 17 at j = 289: u = 224419 + 289*262144 = 75984035, B = 43766804242, arrivals 156/210. -/
theorem cell17_arrivals :
    iter 156 43766804242 = 1 ∧ iter 210 393901238177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43766804242 ↔ P 393901238177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 43766804242 = iter 209 393901238177 := by
  decide +kernel
/-- Cell 18 at j = 289: u = 93347 + 289*524288 = 151612579, B = 87328845586, arrivals 100/146. -/
theorem cell18_arrivals :
    iter 100 87328845586 = 1 ∧ iter 146 785959610273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87328845586 ↔ P 785959610273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 87328845586 = iter 145 785959610273 := by
  decide +kernel
/-- Cell 28 at j = 289: u = 409824419 + 289*452984832 = 131322440867, B = 75641725939474, arrivals 227/216. -/
theorem cell28_arrivals :
    iter 227 75641725939474 = 1 ∧ iter 216 680775533455265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75641725939474 ↔ P 680775533455265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 75641725939474 ≠ iter k 680775533455265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 289: [0, 1, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 333010 ≠ iter k 2997089 ∧
    iter k 666514 ≠ iter k 5998625 ∧
    iter k 1367895826 ≠ iter k 12311062433 ∧
    iter k 2729209618 ≠ iter k 24562886561 ∧
    iter k 5461274386 ≠ iter k 49151469473 ∧
    iter k 75641725939474 ≠ iter k 680775533455265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ289
