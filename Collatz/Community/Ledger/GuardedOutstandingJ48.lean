set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 48.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 48, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 48 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 48.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ48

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










/-- Cell 0 at j = 48: u = 0 + 48*2 = 96, B = 55378, arrivals 54/146. -/
theorem cell0_arrivals :
    iter 54 55378 = 1 ∧ iter 146 498401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55378 ↔ P 498401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 55378 = iter 145 498401 := by
  decide +kernel
/-- Cell 1 at j = 48: u = 1 + 48*4 = 193, B = 111250, arrivals 101/77. -/
theorem cell1_arrivals :
    iter 101 111250 = 1 ∧ iter 77 1001249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111250 ↔ P 1001249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 111250 = iter 100 1001249 := by
  decide +kernel
/-- Cell 2 at j = 48: u = 7 + 48*8 = 391, B = 225298, arrivals 75/94. -/
theorem cell2_arrivals :
    iter 75 225298 = 1 ∧ iter 94 2027681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225298 ↔ P 2027681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 225298 ≠ iter k 2027681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 48: u = 11 + 48*16 = 779, B = 448786, arrivals 65/149. -/
theorem cell3_arrivals :
    iter 65 448786 = 1 ∧ iter 149 4039073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448786 ↔ P 4039073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 448786 = iter 148 4039073 := by
  decide +kernel
/-- Cell 4 at j = 48: u = 19 + 48*32 = 1555, B = 895762, arrivals 93/169. -/
theorem cell4_arrivals :
    iter 93 895762 = 1 ∧ iter 169 8061857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895762 ↔ P 8061857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 895762 = iter 168 8061857 := by
  decide +kernel
/-- Cell 5 at j = 48: u = 3 + 48*64 = 3075, B = 1771282, arrivals 86/97. -/
theorem cell5_arrivals :
    iter 86 1771282 = 1 ∧ iter 97 15941537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1771282 ↔ P 15941537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1771282 ≠ iter k 15941537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 48: u = 99 + 48*128 = 6243, B = 3596050, arrivals 63/95. -/
theorem cell6_arrivals :
    iter 63 3596050 = 1 ∧ iter 95 32364449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3596050 ↔ P 32364449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 2. -/
theorem cell6_meet : iter 94 3596050 = iter 94 32364449 := by
  decide +kernel
/-- Cell 7 at j = 48: u = 35 + 48*256 = 12323, B = 7098130, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 7098130 = 1 ∧ iter 153 63883169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7098130 ↔ P 63883169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 710615. -/
theorem cell7_meet : iter 16 7098130 = iter 16 63883169 := by
  decide +kernel
/-- Cell 8 at j = 48: u = 419 + 48*512 = 24995, B = 14397202, arrivals 65/65. -/
theorem cell8_arrivals :
    iter 65 14397202 = 1 ∧ iter 65 129574817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14397202 ↔ P 129574817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1081010. -/
theorem cell8_meet : iter 18 14397202 = iter 18 129574817 := by
  decide +kernel
/-- Cell 9 at j = 48: u = 675 + 48*1024 = 49827, B = 28700434, arrivals 90/155. -/
theorem cell9_arrivals :
    iter 90 28700434 = 1 ∧ iter 155 258303905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28700434 ↔ P 258303905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 28700434 ≠ iter k 258303905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 48: u = 163 + 48*2048 = 98467, B = 56717074, arrivals 91/175. -/
theorem cell10_arrivals :
    iter 91 56717074 = 1 ∧ iter 175 510453665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56717074 ↔ P 510453665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 56717074 = iter 174 510453665 := by
  decide +kernel
/-- Cell 11 at j = 48: u = 1187 + 48*4096 = 197795, B = 113930002, arrivals 103/119. -/
theorem cell11_arrivals :
    iter 103 113930002 = 1 ∧ iter 119 1025370017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113930002 ↔ P 1025370017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 118, value 2. -/
theorem cell11_meet : iter 118 113930002 = iter 118 1025370017 := by
  decide +kernel
/-- Cell 12 at j = 48: u = 7331 + 48*8192 = 400547, B = 230715154, arrivals 74/120. -/
theorem cell12_arrivals :
    iter 74 230715154 = 1 ∧ iter 120 2076436385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230715154 ↔ P 2076436385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 2. -/
theorem cell12_meet : iter 119 230715154 = iter 119 2076436385 := by
  decide +kernel
/-- Cell 13 at j = 48: u = 3235 + 48*16384 = 789667, B = 454848274, arrivals 151/178. -/
theorem cell13_arrivals :
    iter 151 454848274 = 1 ∧ iter 178 4093634465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454848274 ↔ P 4093634465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 454848274 ≠ iter k 4093634465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 48: u = 11427 + 48*32768 = 1584291, B = 912551698, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 912551698 = 1 ∧ iter 152 8212965281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912551698 ↔ P 8212965281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 3429803. -/
theorem cell14_meet : iter 35 912551698 = iter 35 8212965281 := by
  decide +kernel
/-- Cell 16 at j = 48: u = 27811 + 48*131072 = 6319267, B = 3639897874, arrivals 143/92. -/
theorem cell16_arrivals :
    iter 143 3639897874 = 1 ∧ iter 92 32759080865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3639897874 ↔ P 32759080865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 3639897874 ≠ iter k 32759080865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 48: u = 224419 + 48*262144 = 12807331, B = 7377022738, arrivals 106/163. -/
theorem cell17_arrivals :
    iter 106 7377022738 = 1 ∧ iter 163 66393204641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7377022738 ↔ P 66393204641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 7377022738 ≠ iter k 66393204641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 48: u = 93347 + 48*524288 = 25259171, B = 14549282578, arrivals 126/137. -/
theorem cell18_arrivals :
    iter 126 14549282578 = 1 ∧ iter 137 130943543201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14549282578 ↔ P 130943543201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 14549282578 ≠ iter k 130943543201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 48: u = 409824419 + 48*452984832 = 22153096355, B = 12760183500562, arrivals 261/150. -/
theorem cell28_arrivals :
    iter 261 12760183500562 = 1 ∧ iter 150 114841651505057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12760183500562 ↔ P 114841651505057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 12760183500562 ≠ iter k 114841651505057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 48: [2, 5, 9, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 225298 ≠ iter k 2027681 ∧
    iter k 1771282 ≠ iter k 15941537 ∧
    iter k 28700434 ≠ iter k 258303905 ∧
    iter k 454848274 ≠ iter k 4093634465 ∧
    iter k 3639897874 ≠ iter k 32759080865 ∧
    iter k 7377022738 ≠ iter k 66393204641 ∧
    iter k 14549282578 ≠ iter k 130943543201 ∧
    iter k 12760183500562 ≠ iter k 114841651505057 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ48
