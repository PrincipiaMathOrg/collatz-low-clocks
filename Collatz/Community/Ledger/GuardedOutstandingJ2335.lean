set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2335.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2335, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2335 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2335.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2335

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










/-- Cell 0 at j = 2335: u = 0 + 2335*2 = 4670, B = 2690002, arrivals 150/145. -/
theorem cell0_arrivals :
    iter 150 2690002 = 1 ∧ iter 145 24210017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2690002 ↔ P 24210017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2690002 ≠ iter k 24210017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2335: u = 1 + 2335*4 = 9341, B = 5380498, arrivals 86/97. -/
theorem cell1_arrivals :
    iter 86 5380498 = 1 ∧ iter 97 48424481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5380498 ↔ P 48424481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5380498 ≠ iter k 48424481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2335: u = 7 + 2335*8 = 18687, B = 10763794, arrivals 87/152. -/
theorem cell2_arrivals :
    iter 87 10763794 = 1 ∧ iter 152 96874145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10763794 ↔ P 96874145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10763794 ≠ iter k 96874145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2335: u = 11 + 2335*16 = 37371, B = 21525778, arrivals 153/153. -/
theorem cell3_arrivals :
    iter 153 21525778 = 1 ∧ iter 153 193732001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21525778 ↔ P 193732001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 23066. -/
theorem cell3_meet : iter 59 21525778 = iter 59 193732001 := by
  decide +kernel
/-- Cell 4 at j = 2335: u = 19 + 2335*32 = 74739, B = 43049746, arrivals 127/100. -/
theorem cell4_arrivals :
    iter 127 43049746 = 1 ∧ iter 100 387447713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43049746 ↔ P 387447713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43049746 ≠ iter k 387447713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2335: u = 3 + 2335*64 = 149443, B = 86079250, arrivals 128/155. -/
theorem cell5_arrivals :
    iter 128 86079250 = 1 ∧ iter 155 774713249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86079250 ↔ P 774713249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86079250 ≠ iter k 774713249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2335: u = 99 + 2335*128 = 298979, B = 172211986, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 172211986 = 1 ∧ iter 129 1549907873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172211986 ↔ P 1549907873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 767117. -/
theorem cell6_meet : iter 30 172211986 = iter 30 1549907873 := by
  decide +kernel
/-- Cell 7 at j = 2335: u = 35 + 2335*256 = 597795, B = 344330002, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 344330002 = 1 ∧ iter 130 3098970017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344330002 ↔ P 3098970017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 77561732. -/
theorem cell7_meet : iter 18 344330002 = iter 18 3098970017 := by
  decide +kernel
/-- Cell 8 at j = 2335: u = 419 + 2335*512 = 1195939, B = 688860946, arrivals 131/177. -/
theorem cell8_arrivals :
    iter 131 688860946 = 1 ∧ iter 177 6199748513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688860946 ↔ P 6199748513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 688860946 = iter 176 6199748513 := by
  decide +kernel
/-- Cell 9 at j = 2335: u = 675 + 2335*1024 = 2391715, B = 1377627922, arrivals 102/140. -/
theorem cell9_arrivals :
    iter 102 1377627922 = 1 ∧ iter 140 12398651297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1377627922 ↔ P 12398651297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1377627922 = iter 139 12398651297 := by
  decide +kernel
/-- Cell 10 at j = 2335: u = 163 + 2335*2048 = 4782243, B = 2754572050, arrivals 103/141. -/
theorem cell10_arrivals :
    iter 103 2754572050 = 1 ∧ iter 141 24791148449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2754572050 ↔ P 24791148449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 2754572050 = iter 140 24791148449 := by
  decide +kernel
/-- Cell 11 at j = 2335: u = 1187 + 2335*4096 = 9565347, B = 5509639954, arrivals 104/107. -/
theorem cell11_arrivals :
    iter 104 5509639954 = 1 ∧ iter 107 49586759585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5509639954 ↔ P 49586759585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5509639954 ≠ iter k 49586759585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2335: u = 7331 + 2335*8192 = 19135651, B = 11022135058, arrivals 97/143. -/
theorem cell12_arrivals :
    iter 97 11022135058 = 1 ∧ iter 143 99199215521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11022135058 ↔ P 99199215521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 11022135058 = iter 142 99199215521 := by
  decide +kernel
/-- Cell 13 at j = 2335: u = 3235 + 2335*16384 = 38259875, B = 22037688082, arrivals 109/109. -/
theorem cell13_arrivals :
    iter 109 22037688082 = 1 ∧ iter 109 198339192737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22037688082 ↔ P 198339192737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 81992. -/
theorem cell13_meet : iter 64 22037688082 = iter 64 198339192737 := by
  decide +kernel
/-- Cell 14 at j = 2335: u = 11427 + 2335*32768 = 76524707, B = 44078231314, arrivals 183/159. -/
theorem cell14_arrivals :
    iter 183 44078231314 = 1 ∧ iter 159 396704081825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44078231314 ↔ P 396704081825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 44078231314 = iter 182 396704081825 := by
  decide +kernel
/-- Cell 16 at j = 2335: u = 27811 + 2335*131072 = 306080931, B = 176302616338, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 176302616338 = 1 ∧ iter 139 1586723547041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176302616338 ↔ P 1586723547041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 1667. -/
theorem cell16_meet : iter 117 176302616338 = iter 117 1586723547041 := by
  decide +kernel
/-- Cell 17 at j = 2335: u = 224419 + 2335*262144 = 612330659, B = 352702459666, arrivals 113/113. -/
theorem cell17_arrivals :
    iter 113 352702459666 = 1 ∧ iter 113 3174322136993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352702459666 ↔ P 3174322136993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 32843. -/
theorem cell17_meet : iter 82 352702459666 = iter 82 3174322136993 := by
  decide +kernel
/-- Cell 18 at j = 2335: u = 93347 + 2335*524288 = 1224305827, B = 705200156434, arrivals 168/271. -/
theorem cell18_arrivals :
    iter 168 705200156434 = 1 ∧ iter 271 6346801407905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705200156434 ↔ P 6346801407905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 705200156434 ≠ iter k 6346801407905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2335: u = 409824419 + 2335*452984832 = 1058129407139, B = 609482538512146, arrivals 146/249. -/
theorem cell28_arrivals :
    iter 146 609482538512146 = 1 ∧ iter 249 5485342846609313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609482538512146 ↔ P 5485342846609313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 609482538512146 ≠ iter k 5485342846609313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2335: [0, 1, 2, 4, 5, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2690002 ≠ iter k 24210017 ∧
    iter k 5380498 ≠ iter k 48424481 ∧
    iter k 10763794 ≠ iter k 96874145 ∧
    iter k 43049746 ≠ iter k 387447713 ∧
    iter k 86079250 ≠ iter k 774713249 ∧
    iter k 5509639954 ≠ iter k 49586759585 ∧
    iter k 705200156434 ≠ iter k 6346801407905 ∧
    iter k 609482538512146 ≠ iter k 5485342846609313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2335
