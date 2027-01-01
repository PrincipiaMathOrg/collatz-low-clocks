set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 279.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 279, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 279 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 279.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ279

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










/-- Cell 0 at j = 279: u = 0 + 279*2 = 558, B = 321490, arrivals 50/112. -/
theorem cell0_arrivals :
    iter 50 321490 = 1 ∧ iter 112 2893409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321490 ↔ P 2893409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 321490 = iter 111 2893409 := by
  decide +kernel
/-- Cell 1 at j = 279: u = 1 + 279*4 = 1117, B = 643474, arrivals 83/151. -/
theorem cell1_arrivals :
    iter 83 643474 = 1 ∧ iter 151 5791265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643474 ↔ P 5791265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 643474 = iter 150 5791265 := by
  decide +kernel
/-- Cell 2 at j = 279: u = 7 + 279*8 = 2239, B = 1289746, arrivals 57/57. -/
theorem cell2_arrivals :
    iter 57 1289746 = 1 ∧ iter 57 11607713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1289746 ↔ P 11607713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 326837. -/
theorem cell2_meet : iter 21 1289746 = iter 21 11607713 := by
  decide +kernel
/-- Cell 3 at j = 279: u = 11 + 279*16 = 4475, B = 2577682, arrivals 115/142. -/
theorem cell3_arrivals :
    iter 115 2577682 = 1 ∧ iter 142 23199137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2577682 ↔ P 23199137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2577682 ≠ iter k 23199137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 279: u = 19 + 279*32 = 8947, B = 5153554, arrivals 86/143. -/
theorem cell4_arrivals :
    iter 86 5153554 = 1 ∧ iter 143 46381985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5153554 ↔ P 46381985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5153554 ≠ iter k 46381985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 279: u = 3 + 279*64 = 17859, B = 10286866, arrivals 182/144. -/
theorem cell5_arrivals :
    iter 182 10286866 = 1 ∧ iter 144 92581793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10286866 ↔ P 92581793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 10286866 = iter 181 92581793 := by
  decide +kernel
/-- Cell 6 at j = 279: u = 99 + 279*128 = 35811, B = 20627218, arrivals 145/137. -/
theorem cell6_arrivals :
    iter 145 20627218 = 1 ∧ iter 137 185644961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20627218 ↔ P 185644961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 20627218 = iter 144 185644961 := by
  decide +kernel
/-- Cell 7 at j = 279: u = 35 + 279*256 = 71459, B = 41160466, arrivals 154/57. -/
theorem cell7_arrivals :
    iter 154 41160466 = 1 ∧ iter 57 370444193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41160466 ↔ P 370444193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 41160466 ≠ iter k 370444193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 279: u = 419 + 279*512 = 143267, B = 82521874, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 82521874 = 1 ∧ iter 90 742696865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82521874 ↔ P 742696865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 66, value 692. -/
theorem cell8_meet : iter 66 82521874 = iter 66 742696865 := by
  decide +kernel
/-- Cell 9 at j = 279: u = 675 + 279*1024 = 286371, B = 164949778, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 164949778 = 1 ∧ iter 91 1484548001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164949778 ↔ P 1484548001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 489845. -/
theorem cell9_meet : iter 29 164949778 = iter 29 1484548001 := by
  decide +kernel
/-- Cell 10 at j = 279: u = 163 + 279*2048 = 571555, B = 329215762, arrivals 187/149. -/
theorem cell10_arrivals :
    iter 187 329215762 = 1 ∧ iter 149 2962941857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329215762 ↔ P 2962941857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 329215762 = iter 186 2962941857 := by
  decide +kernel
/-- Cell 11 at j = 279: u = 1187 + 279*4096 = 1143971, B = 658927378, arrivals 188/291. -/
theorem cell11_arrivals :
    iter 188 658927378 = 1 ∧ iter 291 5930346401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658927378 ↔ P 5930346401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 658927378 ≠ iter k 5930346401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 279: u = 7331 + 279*8192 = 2292899, B = 1320709906, arrivals 143/159. -/
theorem cell12_arrivals :
    iter 143 1320709906 = 1 ∧ iter 159 11886389153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1320709906 ↔ P 11886389153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 1320709906 = iter 158 11886389153 := by
  decide +kernel
/-- Cell 13 at j = 279: u = 3235 + 279*16384 = 4574371, B = 2634837778, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 2634837778 = 1 ∧ iter 133 23713540001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2634837778 ↔ P 23713540001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 1487123. -/
theorem cell13_meet : iter 52 2634837778 = iter 52 23713540001 := by
  decide +kernel
/-- Cell 14 at j = 279: u = 11427 + 279*32768 = 9153699, B = 5272530706, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 5272530706 = 1 ∧ iter 148 47452776353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5272530706 ↔ P 47452776353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 71, value 37241. -/
theorem cell14_meet : iter 71 5272530706 = iter 71 47452776353 := by
  decide +kernel
/-- Cell 16 at j = 279: u = 27811 + 279*131072 = 36596899, B = 21079813906, arrivals 98/136. -/
theorem cell16_arrivals :
    iter 98 21079813906 = 1 ∧ iter 136 189718325153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21079813906 ↔ P 189718325153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 135, value 2. -/
theorem cell16_meet : iter 135 21079813906 = iter 135 189718325153 := by
  decide +kernel
/-- Cell 17 at j = 279: u = 224419 + 279*262144 = 73362595, B = 42256854802, arrivals 324/118. -/
theorem cell17_arrivals :
    iter 324 42256854802 = 1 ∧ iter 118 380311693217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42256854802 ↔ P 380311693217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 323, value 2. -/
theorem cell17_meet : iter 323 42256854802 = iter 323 380311693217 := by
  decide +kernel
/-- Cell 18 at j = 279: u = 93347 + 279*524288 = 146369699, B = 84308946706, arrivals 103/122. -/
theorem cell18_arrivals :
    iter 103 84308946706 = 1 ∧ iter 122 758780520353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84308946706 ↔ P 758780520353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 84308946706 ≠ iter k 758780520353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 279: u = 409824419 + 279*452984832 = 126792592547, B = 73032533307154, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 73032533307154 = 1 ∧ iter 208 657292799764385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73032533307154 ↔ P 657292799764385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 11437118102. -/
theorem cell28_meet : iter 38 73032533307154 = iter 38 657292799764385 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 279: [3, 4, 7, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2577682 ≠ iter k 23199137 ∧
    iter k 5153554 ≠ iter k 46381985 ∧
    iter k 41160466 ≠ iter k 370444193 ∧
    iter k 658927378 ≠ iter k 5930346401 ∧
    iter k 84308946706 ≠ iter k 758780520353 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ279
