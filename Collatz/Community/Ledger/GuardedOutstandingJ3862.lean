set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3862.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3862, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3862 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3862.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3862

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










/-- Cell 0 at j = 3862: u = 0 + 3862*2 = 7724, B = 4449106, arrivals 111/184. -/
theorem cell0_arrivals :
    iter 111 4449106 = 1 ∧ iter 184 40041953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4449106 ↔ P 40041953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4449106 ≠ iter k 40041953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3862: u = 1 + 3862*4 = 15449, B = 8898706, arrivals 166/166. -/
theorem cell1_arrivals :
    iter 166 8898706 = 1 ∧ iter 166 80088353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8898706 ↔ P 80088353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 890876. -/
theorem cell1_meet : iter 16 8898706 = iter 16 80088353 := by
  decide +kernel
/-- Cell 2 at j = 3862: u = 7 + 3862*8 = 30903, B = 17800210, arrivals 140/129. -/
theorem cell2_arrivals :
    iter 140 17800210 = 1 ∧ iter 129 160201889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17800210 ↔ P 160201889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17800210 ≠ iter k 160201889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3862: u = 11 + 3862*16 = 61803, B = 35598610, arrivals 98/187. -/
theorem cell3_arrivals :
    iter 98 35598610 = 1 ∧ iter 187 320387489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35598610 ↔ P 320387489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35598610 ≠ iter k 320387489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3862: u = 19 + 3862*32 = 123603, B = 71195410, arrivals 188/188. -/
theorem cell4_arrivals :
    iter 188 71195410 = 1 ∧ iter 188 640758689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71195410 ↔ P 640758689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2450. -/
theorem cell4_meet : iter 102 71195410 = iter 102 640758689 := by
  decide +kernel
/-- Cell 5 at j = 3862: u = 3 + 3862*64 = 247171, B = 142370578, arrivals 124/132. -/
theorem cell5_arrivals :
    iter 124 142370578 = 1 ∧ iter 132 1281335201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142370578 ↔ P 1281335201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 142370578 = iter 131 1281335201 := by
  decide +kernel
/-- Cell 6 at j = 3862: u = 99 + 3862*128 = 494435, B = 284794642, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 284794642 = 1 ∧ iter 101 2563151777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284794642 ↔ P 2563151777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 9633539. -/
theorem cell6_meet : iter 35 284794642 = iter 35 2563151777 := by
  decide +kernel
/-- Cell 7 at j = 3862: u = 35 + 3862*256 = 988707, B = 569495314, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 569495314 = 1 ∧ iter 88 5125457825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569495314 ↔ P 5125457825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 64, value 236. -/
theorem cell7_meet : iter 64 569495314 = iter 64 5125457825 := by
  decide +kernel
/-- Cell 8 at j = 3862: u = 419 + 3862*512 = 1977763, B = 1139191570, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 1139191570 = 1 ∧ iter 103 10252724129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139191570 ↔ P 10252724129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 1910. -/
theorem cell8_meet : iter 81 1139191570 = iter 81 10252724129 := by
  decide +kernel
/-- Cell 9 at j = 3862: u = 675 + 3862*1024 = 3955363, B = 2278289170, arrivals 120/109. -/
theorem cell9_arrivals :
    iter 120 2278289170 = 1 ∧ iter 109 20504602529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2278289170 ↔ P 20504602529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2278289170 ≠ iter k 20504602529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3862: u = 163 + 3862*2048 = 7909539, B = 4555894546, arrivals 121/137. -/
theorem cell10_arrivals :
    iter 121 4555894546 = 1 ∧ iter 137 41003050913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4555894546 ↔ P 41003050913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 4555894546 = iter 136 41003050913 := by
  decide +kernel
/-- Cell 11 at j = 3862: u = 1187 + 3862*4096 = 15819939, B = 9112284946, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9112284946 = 1 ∧ iter 138 82010564513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9112284946 ↔ P 82010564513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 25427. -/
theorem cell11_meet : iter 66 9112284946 = iter 66 82010564513 := by
  decide +kernel
/-- Cell 12 at j = 3862: u = 7331 + 3862*8192 = 31644835, B = 18227425042, arrivals 196/93. -/
theorem cell12_arrivals :
    iter 196 18227425042 = 1 ∧ iter 93 164046825377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18227425042 ↔ P 164046825377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18227425042 ≠ iter k 164046825377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3862: u = 3235 + 3862*16384 = 63278243, B = 36448268050, arrivals 140/205. -/
theorem cell13_arrivals :
    iter 140 36448268050 = 1 ∧ iter 205 328034412449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36448268050 ↔ P 328034412449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36448268050 ≠ iter k 328034412449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3862: u = 11427 + 3862*32768 = 126561443, B = 72899391250, arrivals 95/236. -/
theorem cell14_arrivals :
    iter 95 72899391250 = 1 ∧ iter 236 656094521249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72899391250 ↔ P 656094521249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72899391250 ≠ iter k 656094521249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3862: u = 27811 + 3862*131072 = 506227875, B = 291587256082, arrivals 143/181. -/
theorem cell16_arrivals :
    iter 143 291587256082 = 1 ∧ iter 181 2624285304737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291587256082 ↔ P 2624285304737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 291587256082 = iter 180 2624285304737 := by
  decide +kernel
/-- Cell 17 at j = 3862: u = 224419 + 3862*262144 = 1012624547, B = 583271739154, arrivals 201/228. -/
theorem cell17_arrivals :
    iter 201 583271739154 = 1 ∧ iter 228 5249445652385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583271739154 ↔ P 5249445652385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 583271739154 ≠ iter k 5249445652385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3862: u = 93347 + 3862*524288 = 2024893603, B = 1166338715410, arrivals 183/145. -/
theorem cell18_arrivals :
    iter 183 1166338715410 = 1 ∧ iter 145 10497048438689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166338715410 ↔ P 10497048438689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1166338715410 = iter 182 10497048438689 := by
  decide +kernel
/-- Cell 28 at j = 3862: u = 409824419 + 3862*452984832 = 1749837245603, B = 1007906253467410, arrivals 272/348. -/
theorem cell28_arrivals :
    iter 272 1007906253467410 = 1 ∧ iter 348 9071156281206689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007906253467410 ↔ P 9071156281206689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 347, value 2. -/
theorem cell28_meet : iter 347 1007906253467410 = iter 347 9071156281206689 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3862: [0, 2, 3, 9, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4449106 ≠ iter k 40041953 ∧
    iter k 17800210 ≠ iter k 160201889 ∧
    iter k 35598610 ≠ iter k 320387489 ∧
    iter k 2278289170 ≠ iter k 20504602529 ∧
    iter k 18227425042 ≠ iter k 164046825377 ∧
    iter k 36448268050 ≠ iter k 328034412449 ∧
    iter k 72899391250 ≠ iter k 656094521249 ∧
    iter k 583271739154 ≠ iter k 5249445652385 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3862
