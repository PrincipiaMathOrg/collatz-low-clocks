set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2391.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2391, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2391 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2391.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2391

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










/-- Cell 0 at j = 2391: u = 0 + 2391*2 = 4782, B = 2754514, arrivals 123/104. -/
theorem cell0_arrivals :
    iter 123 2754514 = 1 ∧ iter 104 24790625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2754514 ↔ P 24790625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2754514 ≠ iter k 24790625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2391: u = 1 + 2391*4 = 9565, B = 5509522, arrivals 48/140. -/
theorem cell1_arrivals :
    iter 48 5509522 = 1 ∧ iter 140 49585697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5509522 ↔ P 49585697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5509522 = iter 139 49585697 := by
  decide +kernel
/-- Cell 2 at j = 2391: u = 7 + 2391*8 = 19135, B = 11021842, arrivals 114/76. -/
theorem cell2_arrivals :
    iter 114 11021842 = 1 ∧ iter 76 99196577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11021842 ↔ P 99196577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 11021842 = iter 113 99196577 := by
  decide +kernel
/-- Cell 3 at j = 2391: u = 11 + 2391*16 = 38267, B = 22041874, arrivals 118/218. -/
theorem cell3_arrivals :
    iter 118 22041874 = 1 ∧ iter 218 198376865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22041874 ↔ P 198376865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 217, value 2. -/
theorem cell3_meet : iter 217 22041874 = iter 217 198376865 := by
  decide +kernel
/-- Cell 4 at j = 2391: u = 19 + 2391*32 = 76531, B = 44081938, arrivals 135/116. -/
theorem cell4_arrivals :
    iter 135 44081938 = 1 ∧ iter 116 396737441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44081938 ↔ P 396737441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44081938 ≠ iter k 396737441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2391: u = 3 + 2391*64 = 153027, B = 88143634, arrivals 174/182. -/
theorem cell5_arrivals :
    iter 174 88143634 = 1 ∧ iter 182 793292705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88143634 ↔ P 793292705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 88143634 = iter 181 793292705 := by
  decide +kernel
/-- Cell 6 at j = 2391: u = 99 + 2391*128 = 306147, B = 176340754, arrivals 351/118. -/
theorem cell6_arrivals :
    iter 351 176340754 = 1 ∧ iter 118 1587066785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176340754 ↔ P 1587066785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176340754 ≠ iter k 1587066785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2391: u = 35 + 2391*256 = 612131, B = 352587538, arrivals 176/119. -/
theorem cell7_arrivals :
    iter 176 352587538 = 1 ∧ iter 119 3173287841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352587538 ↔ P 3173287841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 352587538 ≠ iter k 3173287841 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2391: u = 419 + 2391*512 = 1224611, B = 705376018, arrivals 139/85. -/
theorem cell8_arrivals :
    iter 139 705376018 = 1 ∧ iter 85 6348384161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705376018 ↔ P 6348384161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 138, value 2. -/
theorem cell8_meet : iter 138 705376018 = iter 138 6348384161 := by
  decide +kernel
/-- Cell 9 at j = 2391: u = 675 + 2391*1024 = 2449059, B = 1410658066, arrivals 224/224. -/
theorem cell9_arrivals :
    iter 224 1410658066 = 1 ∧ iter 224 12695922593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1410658066 ↔ P 12695922593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 11171126. -/
theorem cell9_meet : iter 26 1410658066 = iter 26 12695922593 := by
  decide +kernel
/-- Cell 10 at j = 2391: u = 163 + 2391*2048 = 4896931, B = 2820632338, arrivals 125/133. -/
theorem cell10_arrivals :
    iter 125 2820632338 = 1 ∧ iter 133 25385691041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2820632338 ↔ P 25385691041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 2820632338 = iter 132 25385691041 := by
  decide +kernel
/-- Cell 11 at j = 2391: u = 1187 + 2391*4096 = 9794723, B = 5641760530, arrivals 123/150. -/
theorem cell11_arrivals :
    iter 123 5641760530 = 1 ∧ iter 150 50775844769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5641760530 ↔ P 50775844769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5641760530 ≠ iter k 50775844769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2391: u = 7331 + 2391*8192 = 19594403, B = 11286376210, arrivals 124/124. -/
theorem cell12_arrivals :
    iter 124 11286376210 = 1 ∧ iter 124 101577385889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11286376210 ↔ P 101577385889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 63, value 755831. -/
theorem cell12_meet : iter 63 11286376210 = iter 63 101577385889 := by
  decide +kernel
/-- Cell 13 at j = 2391: u = 3235 + 2391*16384 = 39177379, B = 22566170386, arrivals 190/209. -/
theorem cell13_arrivals :
    iter 190 22566170386 = 1 ∧ iter 209 203095533473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22566170386 ↔ P 203095533473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22566170386 ≠ iter k 203095533473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2391: u = 11427 + 2391*32768 = 78359715, B = 45135195922, arrivals 91/191. -/
theorem cell14_arrivals :
    iter 91 45135195922 = 1 ∧ iter 191 406216763297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45135195922 ↔ P 406216763297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 45135195922 = iter 190 406216763297 := by
  decide +kernel
/-- Cell 16 at j = 2391: u = 27811 + 2391*131072 = 313420963, B = 180530474770, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 180530474770 = 1 ∧ iter 204 1624774272929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180530474770 ↔ P 1624774272929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 49187. -/
theorem cell16_meet : iter 128 180530474770 = iter 128 1624774272929 := by
  decide +kernel
/-- Cell 17 at j = 2391: u = 224419 + 2391*262144 = 627010723, B = 361158176530, arrivals 156/243. -/
theorem cell17_arrivals :
    iter 156 361158176530 = 1 ∧ iter 243 3250423588769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361158176530 ↔ P 3250423588769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 361158176530 ≠ iter k 3250423588769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2391: u = 93347 + 2391*524288 = 1253665955, B = 722111590162, arrivals 149/206. -/
theorem cell18_arrivals :
    iter 149 722111590162 = 1 ∧ iter 206 6499004311457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722111590162 ↔ P 6499004311457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 722111590162 ≠ iter k 6499004311457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2391: u = 409824419 + 2391*452984832 = 1083496557731, B = 624094017253138, arrivals 238/200. -/
theorem cell28_arrivals :
    iter 238 624094017253138 = 1 ∧ iter 200 5616846155278241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624094017253138 ↔ P 5616846155278241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 624094017253138 = iter 237 5616846155278241 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2391: [0, 4, 6, 7, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2754514 ≠ iter k 24790625 ∧
    iter k 44081938 ≠ iter k 396737441 ∧
    iter k 176340754 ≠ iter k 1587066785 ∧
    iter k 352587538 ≠ iter k 3173287841 ∧
    iter k 5641760530 ≠ iter k 50775844769 ∧
    iter k 22566170386 ≠ iter k 203095533473 ∧
    iter k 361158176530 ≠ iter k 3250423588769 ∧
    iter k 722111590162 ≠ iter k 6499004311457 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2391
