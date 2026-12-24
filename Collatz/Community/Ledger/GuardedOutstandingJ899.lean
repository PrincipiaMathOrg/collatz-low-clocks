set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 899.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 899, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 899 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 899.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ899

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










/-- Cell 0 at j = 899: u = 0 + 899*2 = 1798, B = 1035730, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 1035730 = 1 ∧ iter 166 9321569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035730 ↔ P 9321569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 3161. -/
theorem cell0_meet : iter 67 1035730 = iter 67 9321569 := by
  decide +kernel
/-- Cell 1 at j = 899: u = 1 + 899*4 = 3597, B = 2071954, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 2071954 = 1 ∧ iter 83 18647585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2071954 ↔ P 18647585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 11846. -/
theorem cell1_meet : iter 55 2071954 = iter 55 18647585 := by
  decide +kernel
/-- Cell 2 at j = 899: u = 7 + 899*8 = 7199, B = 4146706, arrivals 92/122. -/
theorem cell2_arrivals :
    iter 92 4146706 = 1 ∧ iter 122 37320353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4146706 ↔ P 37320353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 4146706 = iter 121 37320353 := by
  decide +kernel
/-- Cell 3 at j = 899: u = 11 + 899*16 = 14395, B = 8291602, arrivals 188/85. -/
theorem cell3_arrivals :
    iter 188 8291602 = 1 ∧ iter 85 74624417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8291602 ↔ P 74624417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8291602 ≠ iter k 74624417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 899: u = 19 + 899*32 = 28787, B = 16581394, arrivals 94/113. -/
theorem cell4_arrivals :
    iter 94 16581394 = 1 ∧ iter 113 149232545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16581394 ↔ P 149232545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16581394 ≠ iter k 149232545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 899: u = 3 + 899*64 = 57539, B = 33142546, arrivals 179/198. -/
theorem cell5_arrivals :
    iter 179 33142546 = 1 ∧ iter 198 298282913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33142546 ↔ P 298282913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33142546 ≠ iter k 298282913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 899: u = 99 + 899*128 = 115171, B = 66338578, arrivals 88/88. -/
theorem cell6_arrivals :
    iter 88 66338578 = 1 ∧ iter 88 597047201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66338578 ↔ P 597047201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 9456140. -/
theorem cell6_meet : iter 25 66338578 = iter 25 597047201 := by
  decide +kernel
/-- Cell 7 at j = 899: u = 35 + 899*256 = 230179, B = 132583186, arrivals 219/219. -/
theorem cell7_arrivals :
    iter 219 132583186 = 1 ∧ iter 219 1193248673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132583186 ↔ P 1193248673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 46, value 532133. -/
theorem cell7_meet : iter 46 132583186 = iter 46 1193248673 := by
  decide +kernel
/-- Cell 8 at j = 899: u = 419 + 899*512 = 460707, B = 265367314, arrivals 98/90. -/
theorem cell8_arrivals :
    iter 98 265367314 = 1 ∧ iter 90 2388305825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265367314 ↔ P 2388305825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 97, value 2. -/
theorem cell8_meet : iter 97 265367314 = iter 97 2388305825 := by
  decide +kernel
/-- Cell 9 at j = 899: u = 675 + 899*1024 = 921251, B = 530640658, arrivals 91/137. -/
theorem cell9_arrivals :
    iter 91 530640658 = 1 ∧ iter 137 4775765921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530640658 ↔ P 4775765921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 530640658 = iter 136 4775765921 := by
  decide +kernel
/-- Cell 10 at j = 899: u = 163 + 899*2048 = 1841315, B = 1060597522, arrivals 203/157. -/
theorem cell10_arrivals :
    iter 203 1060597522 = 1 ∧ iter 157 9545377697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060597522 ↔ P 9545377697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 1060597522 = iter 202 9545377697 := by
  decide +kernel
/-- Cell 11 at j = 899: u = 1187 + 899*4096 = 3683491, B = 2121690898, arrivals 242/177. -/
theorem cell11_arrivals :
    iter 242 2121690898 = 1 ∧ iter 177 19095218081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2121690898 ↔ P 19095218081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2121690898 ≠ iter k 19095218081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 899: u = 7331 + 899*8192 = 7371939, B = 4246236946, arrivals 243/140. -/
theorem cell12_arrivals :
    iter 243 4246236946 = 1 ∧ iter 140 38216132513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4246236946 ↔ P 38216132513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4246236946 ≠ iter k 38216132513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 899: u = 3235 + 899*16384 = 14732451, B = 8485891858, arrivals 179/244. -/
theorem cell13_arrivals :
    iter 179 8485891858 = 1 ∧ iter 244 76373026721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8485891858 ↔ P 76373026721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8485891858 ≠ iter k 76373026721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 899: u = 11427 + 899*32768 = 29469859, B = 16974638866, arrivals 180/188. -/
theorem cell14_arrivals :
    iter 180 16974638866 = 1 ∧ iter 188 152771749793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16974638866 ↔ P 152771749793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 16974638866 = iter 187 152771749793 := by
  decide +kernel
/-- Cell 16 at j = 899: u = 27811 + 899*131072 = 117861539, B = 67888246546, arrivals 152/228. -/
theorem cell16_arrivals :
    iter 152 67888246546 = 1 ∧ iter 228 610994218913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67888246546 ↔ P 610994218913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 67888246546 = iter 227 610994218913 := by
  decide +kernel
/-- Cell 17 at j = 899: u = 224419 + 899*262144 = 235891875, B = 135873720082, arrivals 156/126. -/
theorem cell17_arrivals :
    iter 156 135873720082 = 1 ∧ iter 126 1222863480737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135873720082 ↔ P 1222863480737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 135873720082 = iter 155 1222863480737 := by
  decide +kernel
/-- Cell 18 at j = 899: u = 93347 + 899*524288 = 471428259, B = 271542677266, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 271542677266 = 1 ∧ iter 184 2443884095393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271542677266 ↔ P 2443884095393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 7112. -/
theorem cell18_meet : iter 87 271542677266 = iter 87 2443884095393 := by
  decide +kernel
/-- Cell 28 at j = 899: u = 409824419 + 899*452984832 = 407643188387, B = 234802476510994, arrivals 254/319. -/
theorem cell28_arrivals :
    iter 254 234802476510994 = 1 ∧ iter 319 2113222288598945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234802476510994 ↔ P 2113222288598945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 234802476510994 ≠ iter k 2113222288598945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 899: [3, 4, 5, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8291602 ≠ iter k 74624417 ∧
    iter k 16581394 ≠ iter k 149232545 ∧
    iter k 33142546 ≠ iter k 298282913 ∧
    iter k 2121690898 ≠ iter k 19095218081 ∧
    iter k 4246236946 ≠ iter k 38216132513 ∧
    iter k 8485891858 ≠ iter k 76373026721 ∧
    iter k 234802476510994 ≠ iter k 2113222288598945 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ899
