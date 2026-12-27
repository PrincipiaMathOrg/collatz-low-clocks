set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2362.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2362, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2362 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2362.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2362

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










/-- Cell 0 at j = 2362: u = 0 + 2362*2 = 4724, B = 2721106, arrivals 169/150. -/
theorem cell0_arrivals :
    iter 169 2721106 = 1 ∧ iter 150 24489953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2721106 ↔ P 24489953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2721106 ≠ iter k 24489953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2362: u = 1 + 2362*4 = 9449, B = 5442706, arrivals 124/86. -/
theorem cell1_arrivals :
    iter 124 5442706 = 1 ∧ iter 86 48984353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5442706 ↔ P 48984353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5442706 = iter 123 48984353 := by
  decide +kernel
/-- Cell 2 at j = 2362: u = 7 + 2362*8 = 18903, B = 10888210, arrivals 76/87. -/
theorem cell2_arrivals :
    iter 76 10888210 = 1 ∧ iter 87 97993889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10888210 ↔ P 97993889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10888210 ≠ iter k 97993889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2362: u = 11 + 2362*16 = 37803, B = 21774610, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 21774610 = 1 ∧ iter 126 195971489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21774610 ↔ P 195971489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 310736. -/
theorem cell3_meet : iter 41 21774610 = iter 41 195971489 := by
  decide +kernel
/-- Cell 4 at j = 2362: u = 19 + 2362*32 = 75603, B = 43547410, arrivals 127/116. -/
theorem cell4_arrivals :
    iter 127 43547410 = 1 ∧ iter 116 391926689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43547410 ↔ P 391926689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43547410 ≠ iter k 391926689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2362: u = 3 + 2362*64 = 151171, B = 87074578, arrivals 201/174. -/
theorem cell5_arrivals :
    iter 201 87074578 = 1 ∧ iter 174 783671201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87074578 ↔ P 783671201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87074578 ≠ iter k 783671201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2362: u = 99 + 2362*128 = 302435, B = 174202642, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 174202642 = 1 ∧ iter 91 1567823777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174202642 ↔ P 1567823777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 10475777. -/
theorem cell6_meet : iter 31 174202642 = iter 31 1567823777 := by
  decide +kernel
/-- Cell 7 at j = 2362: u = 35 + 2362*256 = 604707, B = 348311314, arrivals 176/68. -/
theorem cell7_arrivals :
    iter 176 348311314 = 1 ∧ iter 68 3134801825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348311314 ↔ P 3134801825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 348311314 = iter 175 3134801825 := by
  decide +kernel
/-- Cell 8 at j = 2362: u = 419 + 2362*512 = 1209763, B = 696823570, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 696823570 = 1 ∧ iter 139 6271412129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696823570 ↔ P 6271412129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 4719512. -/
theorem cell8_meet : iter 50 696823570 = iter 50 6271412129 := by
  decide +kernel
/-- Cell 9 at j = 2362: u = 675 + 2362*1024 = 2419363, B = 1393553170, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1393553170 = 1 ∧ iter 121 12541978529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1393553170 ↔ P 12541978529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 11. -/
theorem cell9_meet : iter 111 1393553170 = iter 111 12541978529 := by
  decide +kernel
/-- Cell 10 at j = 2362: u = 163 + 2362*2048 = 4837539, B = 2786422546, arrivals 133/179. -/
theorem cell10_arrivals :
    iter 133 2786422546 = 1 ∧ iter 179 25077802913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2786422546 ↔ P 25077802913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2786422546 = iter 178 25077802913 := by
  decide +kernel
/-- Cell 11 at j = 2362: u = 1187 + 2362*4096 = 9675939, B = 5573340946, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 5573340946 = 1 ∧ iter 161 50160068513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5573340946 ↔ P 50160068513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 5327. -/
theorem cell11_meet : iter 104 5573340946 = iter 104 50160068513 := by
  decide +kernel
/-- Cell 12 at j = 2362: u = 7331 + 2362*8192 = 19356835, B = 11149537042, arrivals 124/227. -/
theorem cell12_arrivals :
    iter 124 11149537042 = 1 ∧ iter 227 100345833377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11149537042 ↔ P 100345833377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11149537042 ≠ iter k 100345833377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2362: u = 3235 + 2362*16384 = 38702243, B = 22292492050, arrivals 163/174. -/
theorem cell13_arrivals :
    iter 163 22292492050 = 1 ∧ iter 174 200632428449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22292492050 ↔ P 200632428449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22292492050 ≠ iter k 200632428449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2362: u = 11427 + 2362*32768 = 77409443, B = 44587839250, arrivals 210/145. -/
theorem cell14_arrivals :
    iter 210 44587839250 = 1 ∧ iter 145 401290553249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44587839250 ↔ P 401290553249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44587839250 ≠ iter k 401290553249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2362: u = 27811 + 2362*131072 = 309619875, B = 178341048082, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 178341048082 = 1 ∧ iter 166 1605069432737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178341048082 ↔ P 1605069432737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 5891222. -/
theorem cell16_meet : iter 45 178341048082 = iter 45 1605069432737 := by
  decide +kernel
/-- Cell 17 at j = 2362: u = 224419 + 2362*262144 = 619408547, B = 356779323154, arrivals 232/175. -/
theorem cell17_arrivals :
    iter 232 356779323154 = 1 ∧ iter 175 3211013908385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356779323154 ↔ P 3211013908385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 356779323154 ≠ iter k 3211013908385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2362: u = 93347 + 2362*524288 = 1238461603, B = 713353883410, arrivals 206/206. -/
theorem cell18_arrivals :
    iter 206 713353883410 = 1 ∧ iter 206 6420184950689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713353883410 ↔ P 6420184950689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 318121364. -/
theorem cell18_meet : iter 46 713353883410 = iter 46 6420184950689 := by
  decide +kernel
/-- Cell 28 at j = 2362: u = 409824419 + 2362*452984832 = 1070359997603, B = 616527358619410, arrivals 257/184. -/
theorem cell28_arrivals :
    iter 257 616527358619410 = 1 ∧ iter 184 5548746227574689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616527358619410 ↔ P 5548746227574689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 616527358619410 ≠ iter k 5548746227574689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2362: [0, 2, 4, 5, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2721106 ≠ iter k 24489953 ∧
    iter k 10888210 ≠ iter k 97993889 ∧
    iter k 43547410 ≠ iter k 391926689 ∧
    iter k 87074578 ≠ iter k 783671201 ∧
    iter k 11149537042 ≠ iter k 100345833377 ∧
    iter k 22292492050 ≠ iter k 200632428449 ∧
    iter k 44587839250 ≠ iter k 401290553249 ∧
    iter k 356779323154 ≠ iter k 3211013908385 ∧
    iter k 616527358619410 ≠ iter k 5548746227574689 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2362
