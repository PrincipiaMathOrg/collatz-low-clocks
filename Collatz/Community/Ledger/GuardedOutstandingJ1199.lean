set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1199.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1199, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1199 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1199.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1199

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










/-- Cell 0 at j = 1199: u = 0 + 1199*2 = 2398, B = 1381330, arrivals 176/92. -/
theorem cell0_arrivals :
    iter 176 1381330 = 1 ∧ iter 92 12431969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1381330 ↔ P 12431969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 1381330 = iter 175 12431969 := by
  decide +kernel
/-- Cell 1 at j = 1199: u = 1 + 1199*4 = 4797, B = 2763154, arrivals 47/169. -/
theorem cell1_arrivals :
    iter 47 2763154 = 1 ∧ iter 169 24868385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2763154 ↔ P 24868385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 2763154 = iter 168 24868385 := by
  decide +kernel
/-- Cell 2 at j = 1199: u = 7 + 1199*8 = 9599, B = 5529106, arrivals 124/124. -/
theorem cell2_arrivals :
    iter 124 5529106 = 1 ∧ iter 124 49761953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5529106 ↔ P 49761953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 13331. -/
theorem cell2_meet : iter 61 5529106 = iter 61 49761953 := by
  decide +kernel
/-- Cell 3 at j = 1199: u = 11 + 1199*16 = 19195, B = 11056402, arrivals 106/87. -/
theorem cell3_arrivals :
    iter 106 11056402 = 1 ∧ iter 87 99507617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11056402 ↔ P 99507617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11056402 ≠ iter k 99507617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1199: u = 19 + 1199*32 = 38387, B = 22110994, arrivals 110/199. -/
theorem cell4_arrivals :
    iter 110 22110994 = 1 ∧ iter 199 198998945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22110994 ↔ P 198998945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22110994 ≠ iter k 198998945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1199: u = 3 + 1199*64 = 76739, B = 44201746, arrivals 127/70. -/
theorem cell5_arrivals :
    iter 127 44201746 = 1 ∧ iter 70 397815713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44201746 ↔ P 397815713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44201746 ≠ iter k 397815713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1199: u = 99 + 1199*128 = 153571, B = 88456978, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 88456978 = 1 ∧ iter 98 796112801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88456978 ↔ P 796112801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 394031. -/
theorem cell6_meet : iter 30 88456978 = iter 30 796112801 := by
  decide +kernel
/-- Cell 7 at j = 1199: u = 35 + 1199*256 = 306979, B = 176819986, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 176819986 = 1 ∧ iter 175 1591379873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176819986 ↔ P 1591379873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 39829421. -/
theorem cell7_meet : iter 18 176819986 = iter 18 1591379873 := by
  decide +kernel
/-- Cell 8 at j = 1199: u = 419 + 1199*512 = 614307, B = 353840914, arrivals 92/119. -/
theorem cell8_arrivals :
    iter 92 353840914 = 1 ∧ iter 119 3184568225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353840914 ↔ P 3184568225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 353840914 ≠ iter k 3184568225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1199: u = 675 + 1199*1024 = 1228451, B = 707587858, arrivals 150/115. -/
theorem cell9_arrivals :
    iter 150 707587858 = 1 ∧ iter 115 6368290721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707587858 ↔ P 6368290721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 707587858 ≠ iter k 6368290721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1199: u = 163 + 1199*2048 = 2455715, B = 1414491922, arrivals 102/243. -/
theorem cell10_arrivals :
    iter 102 1414491922 = 1 ∧ iter 243 12730427297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1414491922 ↔ P 12730427297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1414491922 ≠ iter k 12730427297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1199: u = 1187 + 1199*4096 = 4912291, B = 2829479698, arrivals 141/179. -/
theorem cell11_arrivals :
    iter 141 2829479698 = 1 ∧ iter 179 25465317281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2829479698 ↔ P 25465317281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 2829479698 = iter 178 25465317281 := by
  decide +kernel
/-- Cell 12 at j = 1199: u = 7331 + 1199*8192 = 9829539, B = 5661814546, arrivals 134/199. -/
theorem cell12_arrivals :
    iter 134 5661814546 = 1 ∧ iter 199 50956330913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5661814546 ↔ P 50956330913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5661814546 ≠ iter k 50956330913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1199: u = 3235 + 1199*16384 = 19647651, B = 11317047058, arrivals 181/189. -/
theorem cell13_arrivals :
    iter 181 11317047058 = 1 ∧ iter 189 101853423521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11317047058 ↔ P 101853423521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 11317047058 = iter 188 101853423521 := by
  decide +kernel
/-- Cell 14 at j = 1199: u = 11427 + 1199*32768 = 39300259, B = 22636949266, arrivals 182/155. -/
theorem cell14_arrivals :
    iter 182 22636949266 = 1 ∧ iter 155 203732543393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22636949266 ↔ P 203732543393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22636949266 ≠ iter k 203732543393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1199: u = 27811 + 1199*131072 = 157183139, B = 90537488146, arrivals 192/122. -/
theorem cell16_arrivals :
    iter 192 90537488146 = 1 ∧ iter 122 814837393313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90537488146 ↔ P 814837393313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 90537488146 = iter 191 814837393313 := by
  decide +kernel
/-- Cell 17 at j = 1199: u = 224419 + 1199*262144 = 314535075, B = 181172203282, arrivals 139/277. -/
theorem cell17_arrivals :
    iter 139 181172203282 = 1 ∧ iter 277 1630549829537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181172203282 ↔ P 1630549829537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 276, value 2. -/
theorem cell17_meet : iter 276 181172203282 = iter 276 1630549829537 := by
  decide +kernel
/-- Cell 18 at j = 1199: u = 93347 + 1199*524288 = 628714659, B = 362139643666, arrivals 156/232. -/
theorem cell18_arrivals :
    iter 156 362139643666 = 1 ∧ iter 232 3259256792993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362139643666 ↔ P 3259256792993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 362139643666 = iter 231 3259256792993 := by
  decide +kernel
/-- Cell 28 at j = 1199: u = 409824419 + 1199*452984832 = 543538637987, B = 313078255480594, arrivals 213/210. -/
theorem cell28_arrivals :
    iter 213 313078255480594 = 1 ∧ iter 210 2817704299325345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313078255480594 ↔ P 2817704299325345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 313078255480594 ≠ iter k 2817704299325345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1199: [3, 4, 5, 8, 9, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11056402 ≠ iter k 99507617 ∧
    iter k 22110994 ≠ iter k 198998945 ∧
    iter k 44201746 ≠ iter k 397815713 ∧
    iter k 353840914 ≠ iter k 3184568225 ∧
    iter k 707587858 ≠ iter k 6368290721 ∧
    iter k 1414491922 ≠ iter k 12730427297 ∧
    iter k 5661814546 ≠ iter k 50956330913 ∧
    iter k 22636949266 ≠ iter k 203732543393 ∧
    iter k 313078255480594 ≠ iter k 2817704299325345 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1199
