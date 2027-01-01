set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3012.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3012, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3012 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3012.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3012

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










/-- Cell 0 at j = 3012: u = 0 + 3012*2 = 6024, B = 3469906, arrivals 152/136. -/
theorem cell0_arrivals :
    iter 152 3469906 = 1 ∧ iter 136 31229153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3469906 ↔ P 31229153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3469906 = iter 151 31229153 := by
  decide +kernel
/-- Cell 1 at j = 3012: u = 1 + 3012*4 = 12049, B = 6940306, arrivals 126/121. -/
theorem cell1_arrivals :
    iter 126 6940306 = 1 ∧ iter 121 62462753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6940306 ↔ P 62462753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6940306 ≠ iter k 62462753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3012: u = 7 + 3012*8 = 24103, B = 13883410, arrivals 62/295. -/
theorem cell2_arrivals :
    iter 62 13883410 = 1 ∧ iter 295 124950689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13883410 ↔ P 124950689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13883410 ≠ iter k 124950689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3012: u = 11 + 3012*16 = 48203, B = 27765010, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 27765010 = 1 ∧ iter 166 249885089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27765010 ↔ P 249885089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 83, value 2828. -/
theorem cell3_meet : iter 83 27765010 = iter 83 249885089 := by
  decide +kernel
/-- Cell 4 at j = 3012: u = 19 + 3012*32 = 96403, B = 55528210, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 55528210 = 1 ∧ iter 156 499753889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55528210 ↔ P 499753889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 46379. -/
theorem cell4_meet : iter 34 55528210 = iter 34 499753889 := by
  decide +kernel
/-- Cell 5 at j = 3012: u = 3 + 3012*64 = 192771, B = 111036178, arrivals 168/73. -/
theorem cell5_arrivals :
    iter 168 111036178 = 1 ∧ iter 73 999325601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111036178 ↔ P 999325601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111036178 ≠ iter k 999325601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3012: u = 99 + 3012*128 = 385635, B = 222125842, arrivals 158/215. -/
theorem cell6_arrivals :
    iter 158 222125842 = 1 ∧ iter 215 1999132577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222125842 ↔ P 1999132577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 222125842 ≠ iter k 1999132577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3012: u = 35 + 3012*256 = 771107, B = 444157714, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 444157714 = 1 ∧ iter 159 3997419425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444157714 ↔ P 3997419425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44465924. -/
theorem cell7_meet : iter 16 444157714 = iter 16 3997419425 := by
  decide +kernel
/-- Cell 8 at j = 3012: u = 419 + 3012*512 = 1542563, B = 888516370, arrivals 217/217. -/
theorem cell8_arrivals :
    iter 217 888516370 = 1 ∧ iter 217 7996647329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888516370 ↔ P 7996647329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 2113256. -/
theorem cell8_meet : iter 42 888516370 = iter 42 7996647329 := by
  decide +kernel
/-- Cell 9 at j = 3012: u = 675 + 3012*1024 = 3084963, B = 1776938770, arrivals 153/161. -/
theorem cell9_arrivals :
    iter 153 1776938770 = 1 ∧ iter 161 15992448929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1776938770 ↔ P 15992448929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 1776938770 = iter 160 15992448929 := by
  decide +kernel
/-- Cell 10 at j = 3012: u = 163 + 3012*2048 = 6168739, B = 3553193746, arrivals 78/219. -/
theorem cell10_arrivals :
    iter 78 3553193746 = 1 ∧ iter 219 31978743713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3553193746 ↔ P 31978743713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3553193746 ≠ iter k 31978743713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3012: u = 1187 + 3012*4096 = 12338339, B = 7106883346, arrivals 101/163. -/
theorem cell11_arrivals :
    iter 101 7106883346 = 1 ∧ iter 163 63961950113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7106883346 ↔ P 63961950113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7106883346 = iter 162 63961950113 := by
  decide +kernel
/-- Cell 12 at j = 3012: u = 7331 + 3012*8192 = 24681635, B = 14216621842, arrivals 148/164. -/
theorem cell12_arrivals :
    iter 148 14216621842 = 1 ∧ iter 164 127949596577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14216621842 ↔ P 127949596577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14216621842 = iter 163 127949596577 := by
  decide +kernel
/-- Cell 13 at j = 3012: u = 3235 + 3012*16384 = 49351843, B = 28426661650, arrivals 119/133. -/
theorem cell13_arrivals :
    iter 119 28426661650 = 1 ∧ iter 133 255839954849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28426661650 ↔ P 255839954849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 2. -/
theorem cell13_meet : iter 132 28426661650 = iter 132 255839954849 := by
  decide +kernel
/-- Cell 14 at j = 3012: u = 11427 + 3012*32768 = 98708643, B = 56856178450, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 56856178450 = 1 ∧ iter 166 511705606049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56856178450 ↔ P 511705606049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 111, value 3827. -/
theorem cell14_meet : iter 111 56856178450 = iter 111 511705606049 := by
  decide +kernel
/-- Cell 16 at j = 3012: u = 27811 + 3012*131072 = 394816675, B = 227414404882, arrivals 106/206. -/
theorem cell16_arrivals :
    iter 106 227414404882 = 1 ∧ iter 206 2046729643937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227414404882 ↔ P 2046729643937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 227414404882 = iter 205 2046729643937 := by
  decide +kernel
/-- Cell 17 at j = 3012: u = 224419 + 3012*262144 = 789802147, B = 454926036754, arrivals 237/310. -/
theorem cell17_arrivals :
    iter 237 454926036754 = 1 ∧ iter 310 4094334330785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454926036754 ↔ P 4094334330785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 454926036754 ≠ iter k 4094334330785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3012: u = 93347 + 3012*524288 = 1579248803, B = 909647310610, arrivals 108/170. -/
theorem cell18_arrivals :
    iter 108 909647310610 = 1 ∧ iter 170 8186825795489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909647310610 ↔ P 8186825795489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 909647310610 = iter 169 8186825795489 := by
  decide +kernel
/-- Cell 28 at j = 3012: u = 409824419 + 3012*452984832 = 1364800138403, B = 786124879720210, arrivals 167/213. -/
theorem cell28_arrivals :
    iter 167 786124879720210 = 1 ∧ iter 213 7075123917481889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786124879720210 ↔ P 7075123917481889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 786124879720210 = iter 212 7075123917481889 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3012: [1, 2, 5, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6940306 ≠ iter k 62462753 ∧
    iter k 13883410 ≠ iter k 124950689 ∧
    iter k 111036178 ≠ iter k 999325601 ∧
    iter k 222125842 ≠ iter k 1999132577 ∧
    iter k 3553193746 ≠ iter k 31978743713 ∧
    iter k 454926036754 ≠ iter k 4094334330785 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3012
