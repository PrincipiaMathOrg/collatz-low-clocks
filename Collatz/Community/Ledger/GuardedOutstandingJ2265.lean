set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2265.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2265, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2265 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2265.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2265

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










/-- Cell 0 at j = 2265: u = 0 + 2265*2 = 4530, B = 2609362, arrivals 142/104. -/
theorem cell0_arrivals :
    iter 142 2609362 = 1 ∧ iter 104 23484257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2609362 ↔ P 23484257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2609362 = iter 141 23484257 := by
  decide +kernel
/-- Cell 1 at j = 2265: u = 1 + 2265*4 = 9061, B = 5219218, arrivals 119/105. -/
theorem cell1_arrivals :
    iter 119 5219218 = 1 ∧ iter 105 46972961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5219218 ↔ P 46972961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 5219218 = iter 118 46972961 := by
  decide +kernel
/-- Cell 2 at j = 2265: u = 7 + 2265*8 = 18127, B = 10441234, arrivals 144/106. -/
theorem cell2_arrivals :
    iter 144 10441234 = 1 ∧ iter 106 93971105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10441234 ↔ P 93971105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10441234 = iter 143 93971105 := by
  decide +kernel
/-- Cell 3 at j = 2265: u = 11 + 2265*16 = 36251, B = 20880658, arrivals 107/191. -/
theorem cell3_arrivals :
    iter 107 20880658 = 1 ∧ iter 191 187925921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20880658 ↔ P 187925921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 190, value 2. -/
theorem cell3_meet : iter 190 20880658 = iter 190 187925921 := by
  decide +kernel
/-- Cell 4 at j = 2265: u = 19 + 2265*32 = 72499, B = 41759506, arrivals 135/211. -/
theorem cell4_arrivals :
    iter 135 41759506 = 1 ∧ iter 211 375835553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41759506 ↔ P 375835553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 210, value 2. -/
theorem cell4_meet : iter 210 41759506 = iter 210 375835553 := by
  decide +kernel
/-- Cell 5 at j = 2265: u = 3 + 2265*64 = 144963, B = 83498770, arrivals 147/166. -/
theorem cell5_arrivals :
    iter 147 83498770 = 1 ∧ iter 166 751488929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83498770 ↔ P 751488929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83498770 ≠ iter k 751488929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2265: u = 99 + 2265*128 = 290019, B = 167051026, arrivals 94/110. -/
theorem cell6_arrivals :
    iter 94 167051026 = 1 ∧ iter 110 1503459233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167051026 ↔ P 1503459233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 167051026 = iter 109 1503459233 := by
  decide +kernel
/-- Cell 7 at j = 2265: u = 35 + 2265*256 = 579875, B = 334008082, arrivals 233/233. -/
theorem cell7_arrivals :
    iter 233 334008082 = 1 ∧ iter 233 3006072737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334008082 ↔ P 3006072737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 50157785. -/
theorem cell7_meet : iter 17 334008082 = iter 17 3006072737 := by
  decide +kernel
/-- Cell 8 at j = 2265: u = 419 + 2265*512 = 1160099, B = 668217106, arrivals 123/150. -/
theorem cell8_arrivals :
    iter 123 668217106 = 1 ∧ iter 150 6013953953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668217106 ↔ P 6013953953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 668217106 ≠ iter k 6013953953 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2265: u = 675 + 2265*1024 = 2320035, B = 1336340242, arrivals 140/124. -/
theorem cell9_arrivals :
    iter 140 1336340242 = 1 ∧ iter 124 12027062177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1336340242 ↔ P 12027062177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1336340242 = iter 139 12027062177 := by
  decide +kernel
/-- Cell 10 at j = 2265: u = 163 + 2265*2048 = 4638883, B = 2671996690, arrivals 114/198. -/
theorem cell10_arrivals :
    iter 114 2671996690 = 1 ∧ iter 198 24047970209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2671996690 ↔ P 24047970209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2671996690 = iter 197 24047970209 := by
  decide +kernel
/-- Cell 11 at j = 2265: u = 1187 + 2265*4096 = 9278627, B = 5344489234, arrivals 115/145. -/
theorem cell11_arrivals :
    iter 115 5344489234 = 1 ∧ iter 145 48100403105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5344489234 ↔ P 48100403105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5344489234 = iter 144 48100403105 := by
  decide +kernel
/-- Cell 12 at j = 2265: u = 7331 + 2265*8192 = 18562211, B = 10691833618, arrivals 127/238. -/
theorem cell12_arrivals :
    iter 127 10691833618 = 1 ∧ iter 238 96226502561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10691833618 ↔ P 96226502561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10691833618 ≠ iter k 96226502561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2265: u = 3235 + 2265*16384 = 37112995, B = 21377085202, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 21377085202 = 1 ∧ iter 147 192393766817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21377085202 ↔ P 192393766817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 9049043. -/
theorem cell13_meet : iter 54 21377085202 = iter 54 192393766817 := by
  decide +kernel
/-- Cell 14 at j = 2265: u = 11427 + 2265*32768 = 74230947, B = 42757025554, arrivals 118/202. -/
theorem cell14_arrivals :
    iter 118 42757025554 = 1 ∧ iter 202 384813229985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42757025554 ↔ P 384813229985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 42757025554 = iter 201 384813229985 := by
  decide +kernel
/-- Cell 16 at j = 2265: u = 27811 + 2265*131072 = 296905891, B = 171017793298, arrivals 120/150. -/
theorem cell16_arrivals :
    iter 120 171017793298 = 1 ∧ iter 150 1539160139681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171017793298 ↔ P 1539160139681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 171017793298 = iter 149 1539160139681 := by
  decide +kernel
/-- Cell 17 at j = 2265: u = 224419 + 2265*262144 = 593980579, B = 342132813586, arrivals 121/243. -/
theorem cell17_arrivals :
    iter 121 342132813586 = 1 ∧ iter 243 3079195322273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342132813586 ↔ P 3079195322273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 342132813586 = iter 242 3079195322273 := by
  decide +kernel
/-- Cell 18 at j = 2265: u = 93347 + 2265*524288 = 1187605667, B = 684060864274, arrivals 122/244. -/
theorem cell18_arrivals :
    iter 122 684060864274 = 1 ∧ iter 244 6156547778465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684060864274 ↔ P 6156547778465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 684060864274 = iter 243 6156547778465 := by
  decide +kernel
/-- Cell 28 at j = 2265: u = 409824419 + 2265*452984832 = 1026420468899, B = 591218190085906, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 591218190085906 = 1 ∧ iter 211 5320963710773153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591218190085906 ↔ P 5320963710773153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 123448769246. -/
theorem cell28_meet : iter 36 591218190085906 = iter 36 5320963710773153 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2265: [5, 8, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 83498770 ≠ iter k 751488929 ∧
    iter k 668217106 ≠ iter k 6013953953 ∧
    iter k 10691833618 ≠ iter k 96226502561 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2265
