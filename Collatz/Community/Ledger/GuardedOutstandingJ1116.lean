set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1116.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1116, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1116 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1116.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1116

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










/-- Cell 0 at j = 1116: u = 0 + 1116*2 = 2232, B = 1285714, arrivals 122/84. -/
theorem cell0_arrivals :
    iter 122 1285714 = 1 ∧ iter 84 11571425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1285714 ↔ P 11571425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 1285714 = iter 121 11571425 := by
  decide +kernel
/-- Cell 1 at j = 1116: u = 1 + 1116*4 = 4465, B = 2571922, arrivals 53/53. -/
theorem cell1_arrivals :
    iter 53 2571922 = 1 ∧ iter 53 23147297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2571922 ↔ P 23147297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 1910. -/
theorem cell1_meet : iter 31 2571922 = iter 31 23147297 := by
  decide +kernel
/-- Cell 2 at j = 1116: u = 7 + 1116*8 = 8935, B = 5146642, arrivals 54/151. -/
theorem cell2_arrivals :
    iter 54 5146642 = 1 ∧ iter 151 46319777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5146642 ↔ P 46319777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5146642 ≠ iter k 46319777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1116: u = 11 + 1116*16 = 17867, B = 10291474, arrivals 144/90. -/
theorem cell3_arrivals :
    iter 144 10291474 = 1 ∧ iter 90 92623265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10291474 ↔ P 92623265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 10291474 = iter 143 92623265 := by
  decide +kernel
/-- Cell 4 at j = 1116: u = 19 + 1116*32 = 35731, B = 20581138, arrivals 56/183. -/
theorem cell4_arrivals :
    iter 56 20581138 = 1 ∧ iter 183 185230241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20581138 ↔ P 185230241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20581138 ≠ iter k 185230241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1116: u = 3 + 1116*64 = 71427, B = 41142034, arrivals 146/89. -/
theorem cell5_arrivals :
    iter 146 41142034 = 1 ∧ iter 89 370278305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41142034 ↔ P 370278305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41142034 ≠ iter k 370278305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1116: u = 99 + 1116*128 = 142947, B = 82337554, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 82337554 = 1 ∧ iter 90 741037985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82337554 ↔ P 741037985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 1956116. -/
theorem cell6_meet : iter 26 82337554 = iter 26 741037985 := by
  decide +kernel
/-- Cell 7 at j = 1116: u = 35 + 1116*256 = 285731, B = 164581138, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 164581138 = 1 ∧ iter 91 1481230241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164581138 ↔ P 1481230241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16476698. -/
theorem cell7_meet : iter 16 164581138 = iter 16 1481230241 := by
  decide +kernel
/-- Cell 8 at j = 1116: u = 419 + 1116*512 = 571811, B = 329363218, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 329363218 = 1 ∧ iter 92 2964268961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329363218 ↔ P 2964268961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 87041. -/
theorem cell8_meet : iter 42 329363218 = iter 42 2964268961 := by
  decide +kernel
/-- Cell 9 at j = 1116: u = 675 + 1116*1024 = 1143459, B = 658632466, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 658632466 = 1 ∧ iter 115 5927692193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658632466 ↔ P 5927692193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 2200403. -/
theorem cell9_meet : iter 32 658632466 = iter 32 5927692193 := by
  decide +kernel
/-- Cell 10 at j = 1116: u = 163 + 1116*2048 = 2285731, B = 1316581138, arrivals 132/159. -/
theorem cell10_arrivals :
    iter 132 1316581138 = 1 ∧ iter 159 11849230241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1316581138 ↔ P 11849230241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1316581138 ≠ iter k 11849230241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1116: u = 1187 + 1116*4096 = 4572323, B = 2633658130, arrivals 236/236. -/
theorem cell11_arrivals :
    iter 236 2633658130 = 1 ∧ iter 236 23702923169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2633658130 ↔ P 23702923169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 1058231. -/
theorem cell11_meet : iter 62 2633658130 = iter 62 23702923169 := by
  decide +kernel
/-- Cell 12 at j = 1116: u = 7331 + 1116*8192 = 9149603, B = 5270171410, arrivals 96/161. -/
theorem cell12_arrivals :
    iter 96 5270171410 = 1 ∧ iter 161 47431542689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5270171410 ↔ P 47431542689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5270171410 ≠ iter k 47431542689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1116: u = 3235 + 1116*16384 = 18287779, B = 10533760786, arrivals 154/360. -/
theorem cell13_arrivals :
    iter 154 10533760786 = 1 ∧ iter 360 94803847073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10533760786 ↔ P 94803847073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 359, value 2. -/
theorem cell13_meet : iter 359 10533760786 = iter 359 94803847073 := by
  decide +kernel
/-- Cell 14 at j = 1116: u = 11427 + 1116*32768 = 36580515, B = 21070376722, arrivals 182/193. -/
theorem cell14_arrivals :
    iter 182 21070376722 = 1 ∧ iter 193 189633390497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21070376722 ↔ P 189633390497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21070376722 ≠ iter k 189633390497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1116: u = 27811 + 1116*131072 = 146304163, B = 84271197970, arrivals 184/165. -/
theorem cell16_arrivals :
    iter 184 84271197970 = 1 ∧ iter 165 758440781729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84271197970 ↔ P 758440781729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 84271197970 ≠ iter k 758440781729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1116: u = 224419 + 1116*262144 = 292777123, B = 168639622930, arrivals 234/139. -/
theorem cell17_arrivals :
    iter 234 168639622930 = 1 ∧ iter 139 1517756606369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168639622930 ↔ P 1517756606369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 168639622930 ≠ iter k 1517756606369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1116: u = 93347 + 1116*524288 = 585198755, B = 337074482962, arrivals 270/197. -/
theorem cell18_arrivals :
    iter 270 337074482962 = 1 ∧ iter 197 3033670346657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337074482962 ↔ P 3033670346657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 337074482962 ≠ iter k 3033670346657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1116: u = 409824419 + 1116*452984832 = 505940896931, B = 291421956632338, arrivals 332/129. -/
theorem cell28_arrivals :
    iter 332 291421956632338 = 1 ∧ iter 129 2622797609691041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291421956632338 ↔ P 2622797609691041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 291421956632338 ≠ iter k 2622797609691041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1116: [2, 4, 5, 10, 12, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5146642 ≠ iter k 46319777 ∧
    iter k 20581138 ≠ iter k 185230241 ∧
    iter k 41142034 ≠ iter k 370278305 ∧
    iter k 1316581138 ≠ iter k 11849230241 ∧
    iter k 5270171410 ≠ iter k 47431542689 ∧
    iter k 21070376722 ≠ iter k 189633390497 ∧
    iter k 84271197970 ≠ iter k 758440781729 ∧
    iter k 168639622930 ≠ iter k 1517756606369 ∧
    iter k 337074482962 ≠ iter k 3033670346657 ∧
    iter k 291421956632338 ≠ iter k 2622797609691041 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1116
