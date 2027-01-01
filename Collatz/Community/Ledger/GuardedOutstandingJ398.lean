set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 398.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 398, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 398 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 398.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ398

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










/-- Cell 0 at j = 398: u = 0 + 398*2 = 796, B = 458578, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 458578 = 1 ∧ iter 92 4127201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458578 ↔ P 4127201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 130736. -/
theorem cell0_meet : iter 24 458578 = iter 24 4127201 := by
  decide +kernel
/-- Cell 1 at j = 398: u = 1 + 398*4 = 1593, B = 917650, arrivals 131/123. -/
theorem cell1_arrivals :
    iter 131 917650 = 1 ∧ iter 123 8258849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917650 ↔ P 8258849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 917650 = iter 130 8258849 := by
  decide +kernel
/-- Cell 2 at j = 398: u = 7 + 398*8 = 3191, B = 1838098, arrivals 113/197. -/
theorem cell2_arrivals :
    iter 113 1838098 = 1 ∧ iter 197 16542881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1838098 ↔ P 16542881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 1838098 = iter 196 16542881 := by
  decide +kernel
/-- Cell 3 at j = 398: u = 11 + 398*16 = 6379, B = 3674386, arrivals 76/141. -/
theorem cell3_arrivals :
    iter 76 3674386 = 1 ∧ iter 141 33069473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3674386 ↔ P 33069473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3674386 ≠ iter k 33069473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 398: u = 19 + 398*32 = 12755, B = 7346962, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 7346962 = 1 ∧ iter 80 66122657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7346962 ↔ P 66122657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 27614. -/
theorem cell4_meet : iter 35 7346962 = iter 35 66122657 := by
  decide +kernel
/-- Cell 5 at j = 398: u = 3 + 398*64 = 25475, B = 14673682, arrivals 154/146. -/
theorem cell5_arrivals :
    iter 154 14673682 = 1 ∧ iter 146 132063137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14673682 ↔ P 132063137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 14673682 = iter 153 132063137 := by
  decide +kernel
/-- Cell 6 at j = 398: u = 99 + 398*128 = 51043, B = 29400850, arrivals 71/220. -/
theorem cell6_arrivals :
    iter 71 29400850 = 1 ∧ iter 220 264607649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29400850 ↔ P 264607649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 29400850 ≠ iter k 264607649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 398: u = 35 + 398*256 = 101923, B = 58707730, arrivals 80/118. -/
theorem cell7_arrivals :
    iter 80 58707730 = 1 ∧ iter 118 528369569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58707730 ↔ P 528369569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 117, value 2. -/
theorem cell7_meet : iter 117 58707730 = iter 117 528369569 := by
  decide +kernel
/-- Cell 8 at j = 398: u = 419 + 398*512 = 204195, B = 117616402, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 117616402 = 1 ∧ iter 119 1058547617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117616402 ↔ P 1058547617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 13246787. -/
theorem cell8_meet : iter 19 117616402 = iter 19 1058547617 := by
  decide +kernel
/-- Cell 9 at j = 398: u = 675 + 398*1024 = 408227, B = 235138834, arrivals 120/147. -/
theorem cell9_arrivals :
    iter 120 235138834 = 1 ∧ iter 147 2116249505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235138834 ↔ P 2116249505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 235138834 ≠ iter k 2116249505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 398: u = 163 + 398*2048 = 815267, B = 469593874, arrivals 83/148. -/
theorem cell10_arrivals :
    iter 83 469593874 = 1 ∧ iter 148 4226344865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469593874 ↔ P 4226344865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 469593874 ≠ iter k 4226344865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 398: u = 1187 + 398*4096 = 1631395, B = 939683602, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 939683602 = 1 ∧ iter 103 8457152417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939683602 ↔ P 8457152417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 4709036. -/
theorem cell11_meet : iter 33 939683602 = iter 33 8457152417 := by
  decide +kernel
/-- Cell 12 at j = 398: u = 7331 + 398*8192 = 3267747, B = 1882222354, arrivals 123/142. -/
theorem cell12_arrivals :
    iter 123 1882222354 = 1 ∧ iter 142 16940001185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1882222354 ↔ P 16940001185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1882222354 ≠ iter k 16940001185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 398: u = 3235 + 398*16384 = 6524067, B = 3757862674, arrivals 200/105. -/
theorem cell13_arrivals :
    iter 200 3757862674 = 1 ∧ iter 105 33820764065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3757862674 ↔ P 33820764065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3757862674 ≠ iter k 33820764065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 398: u = 11427 + 398*32768 = 13053091, B = 7518580498, arrivals 163/136. -/
theorem cell14_arrivals :
    iter 163 7518580498 = 1 ∧ iter 136 67667224481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7518580498 ↔ P 67667224481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7518580498 ≠ iter k 67667224481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 398: u = 27811 + 398*131072 = 52194467, B = 30064013074, arrivals 184/157. -/
theorem cell16_arrivals :
    iter 184 30064013074 = 1 ∧ iter 157 270576117665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30064013074 ↔ P 270576117665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 30064013074 ≠ iter k 270576117665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 398: u = 224419 + 398*262144 = 104557731, B = 60225253138, arrivals 90/231. -/
theorem cell17_arrivals :
    iter 90 60225253138 = 1 ∧ iter 231 542027278241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60225253138 ↔ P 542027278241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 60225253138 ≠ iter k 542027278241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 398: u = 93347 + 398*524288 = 208759971, B = 120245743378, arrivals 186/205. -/
theorem cell18_arrivals :
    iter 186 120245743378 = 1 ∧ iter 205 1082211690401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120245743378 ↔ P 1082211690401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 120245743378 ≠ iter k 1082211690401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 398: u = 409824419 + 398*452984832 = 180697787555, B = 104081925631762, arrivals 191/199. -/
theorem cell28_arrivals :
    iter 191 104081925631762 = 1 ∧ iter 199 936737330685857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104081925631762 ↔ P 936737330685857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 104081925631762 = iter 198 936737330685857 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 398: [3, 6, 9, 10, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3674386 ≠ iter k 33069473 ∧
    iter k 29400850 ≠ iter k 264607649 ∧
    iter k 235138834 ≠ iter k 2116249505 ∧
    iter k 469593874 ≠ iter k 4226344865 ∧
    iter k 1882222354 ≠ iter k 16940001185 ∧
    iter k 3757862674 ≠ iter k 33820764065 ∧
    iter k 7518580498 ≠ iter k 67667224481 ∧
    iter k 30064013074 ≠ iter k 270576117665 ∧
    iter k 60225253138 ≠ iter k 542027278241 ∧
    iter k 120245743378 ≠ iter k 1082211690401 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ398
