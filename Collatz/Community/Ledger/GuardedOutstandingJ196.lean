set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 196.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 196, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 196 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 196.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ196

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










/-- Cell 0 at j = 196: u = 0 + 196*2 = 392, B = 225874, arrivals 75/59. -/
theorem cell0_arrivals :
    iter 75 225874 = 1 ∧ iter 59 2032865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225874 ↔ P 2032865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 225874 = iter 74 2032865 := by
  decide +kernel
/-- Cell 1 at j = 196: u = 1 + 196*4 = 785, B = 452242, arrivals 111/84. -/
theorem cell1_arrivals :
    iter 111 452242 = 1 ∧ iter 84 4070177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452242 ↔ P 4070177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 452242 ≠ iter k 4070177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 196: u = 7 + 196*8 = 1575, B = 907282, arrivals 77/77. -/
theorem cell2_arrivals :
    iter 77 907282 = 1 ∧ iter 77 8165537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907282 ↔ P 8165537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 114959. -/
theorem cell2_meet : iter 22 907282 = iter 22 8165537 := by
  decide +kernel
/-- Cell 3 at j = 196: u = 11 + 196*16 = 3147, B = 1812754, arrivals 78/159. -/
theorem cell3_arrivals :
    iter 78 1812754 = 1 ∧ iter 159 16314785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812754 ↔ P 16314785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1812754 ≠ iter k 16314785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 196: u = 19 + 196*32 = 6291, B = 3623698, arrivals 79/98. -/
theorem cell4_arrivals :
    iter 79 3623698 = 1 ∧ iter 98 32613281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3623698 ↔ P 32613281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3623698 ≠ iter k 32613281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 196: u = 3 + 196*64 = 12547, B = 7227154, arrivals 96/64. -/
theorem cell5_arrivals :
    iter 96 7227154 = 1 ∧ iter 64 65044385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7227154 ↔ P 65044385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 2. -/
theorem cell5_meet : iter 95 7227154 = iter 95 65044385 := by
  decide +kernel
/-- Cell 6 at j = 196: u = 99 + 196*128 = 25187, B = 14507794, arrivals 108/108. -/
theorem cell6_arrivals :
    iter 108 14507794 = 1 ∧ iter 108 130570145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14507794 ↔ P 130570145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 72704. -/
theorem cell6_meet : iter 33 14507794 = iter 33 130570145 := by
  decide +kernel
/-- Cell 7 at j = 196: u = 35 + 196*256 = 50211, B = 28921618, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 28921618 = 1 ∧ iter 98 260294561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28921618 ↔ P 260294561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2895428. -/
theorem cell7_meet : iter 16 28921618 = iter 16 260294561 := by
  decide +kernel
/-- Cell 8 at j = 196: u = 419 + 196*512 = 100771, B = 58044178, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 58044178 = 1 ∧ iter 156 522397601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58044178 ↔ P 522397601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 5690. -/
theorem cell8_meet : iter 110 58044178 = iter 110 522397601 := by
  decide +kernel
/-- Cell 9 at j = 196: u = 675 + 196*1024 = 201379, B = 115994386, arrivals 176/176. -/
theorem cell9_arrivals :
    iter 176 115994386 = 1 ∧ iter 176 1043949473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115994386 ↔ P 1043949473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 3310586. -/
theorem cell9_meet : iter 40 115994386 = iter 40 1043949473 := by
  decide +kernel
/-- Cell 10 at j = 196: u = 163 + 196*2048 = 401571, B = 231304978, arrivals 158/101. -/
theorem cell10_arrivals :
    iter 158 231304978 = 1 ∧ iter 101 2081744801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231304978 ↔ P 2081744801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 231304978 ≠ iter k 2081744801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 196: u = 1187 + 196*4096 = 804003, B = 463105810, arrivals 159/102. -/
theorem cell11_arrivals :
    iter 159 463105810 = 1 ∧ iter 102 4167952289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463105810 ↔ P 4167952289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 463105810 ≠ iter k 4167952289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 196: u = 7331 + 196*8192 = 1612963, B = 929066770, arrivals 133/122. -/
theorem cell12_arrivals :
    iter 133 929066770 = 1 ∧ iter 122 8361600929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929066770 ↔ P 8361600929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 929066770 ≠ iter k 8361600929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 196: u = 3235 + 196*16384 = 3214499, B = 1851551506, arrivals 172/156. -/
theorem cell13_arrivals :
    iter 172 1851551506 = 1 ∧ iter 156 16663963553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1851551506 ↔ P 16663963553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 1851551506 = iter 171 16663963553 := by
  decide +kernel
/-- Cell 14 at j = 196: u = 11427 + 196*32768 = 6433955, B = 3705958162, arrivals 181/143. -/
theorem cell14_arrivals :
    iter 181 3705958162 = 1 ∧ iter 143 33353623457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3705958162 ↔ P 33353623457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 3705958162 = iter 180 33353623457 := by
  decide +kernel
/-- Cell 16 at j = 196: u = 27811 + 196*131072 = 25717923, B = 14813523730, arrivals 145/183. -/
theorem cell16_arrivals :
    iter 145 14813523730 = 1 ∧ iter 183 133321713569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14813523730 ↔ P 133321713569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 14813523730 = iter 182 133321713569 := by
  decide +kernel
/-- Cell 17 at j = 196: u = 224419 + 196*262144 = 51604643, B = 29724274450, arrivals 138/230. -/
theorem cell17_arrivals :
    iter 138 29724274450 = 1 ∧ iter 230 267518470049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29724274450 ↔ P 267518470049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 29724274450 = iter 229 267518470049 := by
  decide +kernel
/-- Cell 18 at j = 196: u = 93347 + 196*524288 = 102853795, B = 59243786002, arrivals 147/101. -/
theorem cell18_arrivals :
    iter 147 59243786002 = 1 ∧ iter 101 533194074017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59243786002 ↔ P 533194074017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 2. -/
theorem cell18_meet : iter 146 59243786002 = iter 146 533194074017 := by
  decide +kernel
/-- Cell 28 at j = 196: u = 409824419 + 196*452984832 = 89194851491, B = 51376234458898, arrivals 179/217. -/
theorem cell28_arrivals :
    iter 179 51376234458898 = 1 ∧ iter 217 462386110130081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51376234458898 ↔ P 462386110130081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 51376234458898 = iter 216 462386110130081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 196: [1, 3, 4, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 452242 ≠ iter k 4070177 ∧
    iter k 1812754 ≠ iter k 16314785 ∧
    iter k 3623698 ≠ iter k 32613281 ∧
    iter k 231304978 ≠ iter k 2081744801 ∧
    iter k 463105810 ≠ iter k 4167952289 ∧
    iter k 929066770 ≠ iter k 8361600929 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ196
