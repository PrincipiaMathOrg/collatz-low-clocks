set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3780.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3780, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3780 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3780.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3780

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










/-- Cell 0 at j = 3780: u = 0 + 3780*2 = 7560, B = 4354642, arrivals 146/84. -/
theorem cell0_arrivals :
    iter 146 4354642 = 1 ∧ iter 84 39191777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4354642 ↔ P 39191777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4354642 = iter 145 39191777 := by
  decide +kernel
/-- Cell 1 at j = 3780: u = 1 + 3780*4 = 15121, B = 8709778, arrivals 85/147. -/
theorem cell1_arrivals :
    iter 85 8709778 = 1 ∧ iter 147 78388001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8709778 ↔ P 78388001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 8709778 = iter 146 78388001 := by
  decide +kernel
/-- Cell 2 at j = 3780: u = 7 + 3780*8 = 30247, B = 17422354, arrivals 140/86. -/
theorem cell2_arrivals :
    iter 140 17422354 = 1 ∧ iter 86 156801185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17422354 ↔ P 156801185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17422354 = iter 139 156801185 := by
  decide +kernel
/-- Cell 3 at j = 3780: u = 11 + 3780*16 = 60491, B = 34842898, arrivals 141/122. -/
theorem cell3_arrivals :
    iter 141 34842898 = 1 ∧ iter 122 313586081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34842898 ↔ P 313586081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34842898 ≠ iter k 313586081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3780: u = 19 + 3780*32 = 120979, B = 69683986, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 69683986 = 1 ∧ iter 123 627155873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69683986 ↔ P 627155873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 101. -/
theorem cell4_meet : iter 105 69683986 = iter 105 627155873 := by
  decide +kernel
/-- Cell 5 at j = 3780: u = 3 + 3780*64 = 241923, B = 139347730, arrivals 124/78. -/
theorem cell5_arrivals :
    iter 124 139347730 = 1 ∧ iter 78 1254129569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139347730 ↔ P 1254129569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 139347730 = iter 123 1254129569 := by
  decide +kernel
/-- Cell 6 at j = 3780: u = 99 + 3780*128 = 483939, B = 278748946, arrivals 90/155. -/
theorem cell6_arrivals :
    iter 90 278748946 = 1 ∧ iter 155 2508740513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278748946 ↔ P 2508740513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278748946 ≠ iter k 2508740513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3780: u = 35 + 3780*256 = 967715, B = 557403922, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 557403922 = 1 ∧ iter 126 5016635297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557403922 ↔ P 5016635297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55803332. -/
theorem cell7_meet : iter 16 557403922 = iter 16 5016635297 := by
  decide +kernel
/-- Cell 8 at j = 3780: u = 419 + 3780*512 = 1935779, B = 1115008786, arrivals 92/165. -/
theorem cell8_arrivals :
    iter 92 1115008786 = 1 ∧ iter 165 10035079073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115008786 ↔ P 10035079073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1115008786 ≠ iter k 10035079073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3780: u = 675 + 3780*1024 = 3871395, B = 2229923602, arrivals 166/155. -/
theorem cell9_arrivals :
    iter 166 2229923602 = 1 ∧ iter 155 20069312417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2229923602 ↔ P 20069312417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2229923602 ≠ iter k 20069312417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3780: u = 163 + 3780*2048 = 7741603, B = 4459163410, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4459163410 = 1 ∧ iter 167 40132470689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4459163410 ↔ P 40132470689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 1939448. -/
theorem cell10_meet : iter 92 4459163410 = iter 92 40132470689 := by
  decide +kernel
/-- Cell 11 at j = 3780: u = 1187 + 3780*4096 = 15484067, B = 8918822674, arrivals 157/160. -/
theorem cell11_arrivals :
    iter 157 8918822674 = 1 ∧ iter 160 80269404065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8918822674 ↔ P 80269404065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8918822674 ≠ iter k 80269404065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3780: u = 7331 + 3780*8192 = 30973091, B = 17840500498, arrivals 150/158. -/
theorem cell12_arrivals :
    iter 150 17840500498 = 1 ∧ iter 158 160564504481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17840500498 ↔ P 160564504481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 17840500498 = iter 157 160564504481 := by
  decide +kernel
/-- Cell 13 at j = 3780: u = 3235 + 3780*16384 = 61934755, B = 35674418962, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 35674418962 = 1 ∧ iter 159 321069770657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35674418962 ↔ P 321069770657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 124, value 641. -/
theorem cell13_meet : iter 124 35674418962 = iter 124 321069770657 := by
  decide +kernel
/-- Cell 14 at j = 3780: u = 11427 + 3780*32768 = 123874467, B = 71351693074, arrivals 160/236. -/
theorem cell14_arrivals :
    iter 160 71351693074 = 1 ∧ iter 236 642165237665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71351693074 ↔ P 642165237665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 71351693074 = iter 235 642165237665 := by
  decide +kernel
/-- Cell 16 at j = 3780: u = 27811 + 3780*131072 = 495479971, B = 285396463378, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 285396463378 = 1 ∧ iter 230 2568568170401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285396463378 ↔ P 2568568170401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 3746. -/
theorem cell16_meet : iter 172 285396463378 = iter 172 2568568170401 := by
  decide +kernel
/-- Cell 17 at j = 3780: u = 224419 + 3780*262144 = 991128739, B = 570890153746, arrivals 163/220. -/
theorem cell17_arrivals :
    iter 163 570890153746 = 1 ∧ iter 220 5138011383713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570890153746 ↔ P 5138011383713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 570890153746 ≠ iter k 5138011383713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3780: u = 93347 + 3780*524288 = 1981901987, B = 1141575544594, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1141575544594 = 1 ∧ iter 137 10274179901345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141575544594 ↔ P 10274179901345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 39863. -/
theorem cell18_meet : iter 85 1141575544594 = iter 85 10274179901345 := by
  decide +kernel
/-- Cell 28 at j = 3780: u = 409824419 + 3780*452984832 = 1712692489379, B = 986510873882386, arrivals 340/329. -/
theorem cell28_arrivals :
    iter 340 986510873882386 = 1 ∧ iter 329 8878597864941473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986510873882386 ↔ P 8878597864941473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 986510873882386 ≠ iter k 8878597864941473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3780: [3, 6, 8, 9, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34842898 ≠ iter k 313586081 ∧
    iter k 278748946 ≠ iter k 2508740513 ∧
    iter k 1115008786 ≠ iter k 10035079073 ∧
    iter k 2229923602 ≠ iter k 20069312417 ∧
    iter k 8918822674 ≠ iter k 80269404065 ∧
    iter k 570890153746 ≠ iter k 5138011383713 ∧
    iter k 986510873882386 ≠ iter k 8878597864941473 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3780
