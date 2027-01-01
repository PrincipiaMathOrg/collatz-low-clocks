set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3648.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3648, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3648 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3648.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3648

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










/-- Cell 0 at j = 3648: u = 0 + 3648*2 = 7296, B = 4202578, arrivals 65/103. -/
theorem cell0_arrivals :
    iter 65 4202578 = 1 ∧ iter 103 37823201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4202578 ↔ P 37823201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 4202578 = iter 102 37823201 := by
  decide +kernel
/-- Cell 1 at j = 3648: u = 1 + 3648*4 = 14593, B = 8405650, arrivals 66/123. -/
theorem cell1_arrivals :
    iter 66 8405650 = 1 ∧ iter 123 75650849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8405650 ↔ P 75650849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8405650 ≠ iter k 75650849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3648: u = 7 + 3648*8 = 29191, B = 16814098, arrivals 105/121. -/
theorem cell2_arrivals :
    iter 105 16814098 = 1 ∧ iter 121 151326881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16814098 ↔ P 151326881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 16814098 = iter 120 151326881 := by
  decide +kernel
/-- Cell 3 at j = 3648: u = 11 + 3648*16 = 58379, B = 33626386, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 33626386 = 1 ∧ iter 106 302637473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33626386 ↔ P 302637473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 20. -/
theorem cell3_meet : iter 100 33626386 = iter 100 302637473 := by
  decide +kernel
/-- Cell 4 at j = 3648: u = 19 + 3648*32 = 116755, B = 67250962, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 67250962 = 1 ∧ iter 161 605258657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67250962 ↔ P 605258657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 14996. -/
theorem cell4_meet : iter 47 67250962 = iter 47 605258657 := by
  decide +kernel
/-- Cell 5 at j = 3648: u = 3 + 3648*64 = 233475, B = 134481682, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 134481682 = 1 ∧ iter 92 1210335137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134481682 ↔ P 1210335137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 15146273. -/
theorem cell5_meet : iter 19 134481682 = iter 19 1210335137 := by
  decide +kernel
/-- Cell 6 at j = 3648: u = 99 + 3648*128 = 467043, B = 269016850, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 269016850 = 1 ∧ iter 174 2421151649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269016850 ↔ P 2421151649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 91, value 78005. -/
theorem cell6_meet : iter 91 269016850 = iter 91 2421151649 := by
  decide +kernel
/-- Cell 7 at j = 3648: u = 35 + 3648*256 = 933923, B = 537939730, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 537939730 = 1 ∧ iter 118 4841457569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537939730 ↔ P 4841457569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53854715. -/
theorem cell7_meet : iter 16 537939730 = iter 16 4841457569 := by
  decide +kernel
/-- Cell 8 at j = 3648: u = 419 + 3648*512 = 1868195, B = 1076080402, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1076080402 = 1 ∧ iter 100 9684723617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076080402 ↔ P 9684723617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 80797160. -/
theorem cell8_meet : iter 18 1076080402 = iter 18 9684723617 := by
  decide +kernel
/-- Cell 9 at j = 3648: u = 675 + 3648*1024 = 3736227, B = 2152066834, arrivals 158/112. -/
theorem cell9_arrivals :
    iter 158 2152066834 = 1 ∧ iter 112 19368601505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2152066834 ↔ P 19368601505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2152066834 = iter 157 19368601505 := by
  decide +kernel
/-- Cell 10 at j = 3648: u = 163 + 3648*2048 = 7471267, B = 4303449874, arrivals 205/132. -/
theorem cell10_arrivals :
    iter 205 4303449874 = 1 ∧ iter 132 38731048865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4303449874 ↔ P 38731048865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4303449874 ≠ iter k 38731048865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3648: u = 1187 + 3648*4096 = 14943395, B = 8607395602, arrivals 103/214. -/
theorem cell11_arrivals :
    iter 103 8607395602 = 1 ∧ iter 214 77466560417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8607395602 ↔ P 77466560417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8607395602 ≠ iter k 77466560417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3648: u = 7331 + 3648*8192 = 29891747, B = 17217646354, arrivals 131/123. -/
theorem cell12_arrivals :
    iter 131 17217646354 = 1 ∧ iter 123 154958817185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17217646354 ↔ P 154958817185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 2. -/
theorem cell12_meet : iter 130 17217646354 = iter 130 154958817185 := by
  decide +kernel
/-- Cell 13 at j = 3648: u = 3235 + 3648*16384 = 59772067, B = 34428710674, arrivals 100/100. -/
theorem cell13_arrivals :
    iter 100 34428710674 = 1 ∧ iter 100 309858396065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34428710674 ↔ P 309858396065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 10930403. -/
theorem cell13_meet : iter 56 34428710674 = iter 56 309858396065 := by
  decide +kernel
/-- Cell 14 at j = 3648: u = 11427 + 3648*32768 = 119549091, B = 68860276498, arrivals 201/163. -/
theorem cell14_arrivals :
    iter 201 68860276498 = 1 ∧ iter 163 619742488481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68860276498 ↔ P 619742488481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 68860276498 = iter 200 619742488481 := by
  decide +kernel
/-- Cell 16 at j = 3648: u = 27811 + 3648*131072 = 478178467, B = 275430797074, arrivals 211/203. -/
theorem cell16_arrivals :
    iter 211 275430797074 = 1 ∧ iter 203 2478877173665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275430797074 ↔ P 2478877173665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 275430797074 = iter 210 2478877173665 := by
  decide +kernel
/-- Cell 17 at j = 3648: u = 224419 + 3648*262144 = 956525731, B = 550958821138, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 550958821138 = 1 ∧ iter 193 4958629390241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550958821138 ↔ P 4958629390241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 30712628. -/
theorem cell17_meet : iter 49 550958821138 = iter 49 4958629390241 := by
  decide +kernel
/-- Cell 18 at j = 3648: u = 93347 + 3648*524288 = 1912695971, B = 1101712879378, arrivals 213/140. -/
theorem cell18_arrivals :
    iter 213 1101712879378 = 1 ∧ iter 140 9915415914401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101712879378 ↔ P 9915415914401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1101712879378 ≠ iter k 9915415914401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3648: u = 409824419 + 3648*452984832 = 1652898491555, B = 952069531135762, arrivals 237/226. -/
theorem cell28_arrivals :
    iter 237 952069531135762 = 1 ∧ iter 226 8568625780221857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952069531135762 ↔ P 8568625780221857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 952069531135762 ≠ iter k 8568625780221857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3648: [1, 10, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8405650 ≠ iter k 75650849 ∧
    iter k 4303449874 ≠ iter k 38731048865 ∧
    iter k 8607395602 ≠ iter k 77466560417 ∧
    iter k 1101712879378 ≠ iter k 9915415914401 ∧
    iter k 952069531135762 ≠ iter k 8568625780221857 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3648
