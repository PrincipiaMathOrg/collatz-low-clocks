set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3544.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3544, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3544 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3544.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3544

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










/-- Cell 0 at j = 3544: u = 0 + 3544*2 = 7088, B = 4082770, arrivals 84/111. -/
theorem cell0_arrivals :
    iter 84 4082770 = 1 ∧ iter 111 36744929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4082770 ↔ P 36744929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4082770 ≠ iter k 36744929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3544: u = 1 + 3544*4 = 14177, B = 8166034, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 8166034 = 1 ∧ iter 85 73494305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8166034 ↔ P 73494305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 258671. -/
theorem cell1_meet : iter 24 8166034 = iter 24 73494305 := by
  decide +kernel
/-- Cell 2 at j = 3544: u = 7 + 3544*8 = 28359, B = 16334866, arrivals 132/189. -/
theorem cell2_arrivals :
    iter 132 16334866 = 1 ∧ iter 189 147013793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16334866 ↔ P 147013793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16334866 ≠ iter k 147013793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3544: u = 11 + 3544*16 = 56715, B = 32667922, arrivals 236/198. -/
theorem cell3_arrivals :
    iter 236 32667922 = 1 ∧ iter 198 294011297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32667922 ↔ P 294011297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 235, value 2. -/
theorem cell3_meet : iter 235 32667922 = iter 235 294011297 := by
  decide +kernel
/-- Cell 4 at j = 3544: u = 19 + 3544*32 = 113427, B = 65334034, arrivals 134/126. -/
theorem cell4_arrivals :
    iter 134 65334034 = 1 ∧ iter 126 588006305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65334034 ↔ P 588006305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 65334034 = iter 133 588006305 := by
  decide +kernel
/-- Cell 5 at j = 3544: u = 3 + 3544*64 = 226819, B = 130647826, arrivals 135/89. -/
theorem cell5_arrivals :
    iter 135 130647826 = 1 ∧ iter 89 1175830433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130647826 ↔ P 1175830433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 130647826 = iter 134 1175830433 := by
  decide +kernel
/-- Cell 6 at j = 3544: u = 99 + 3544*128 = 453731, B = 261349138, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 261349138 = 1 ∧ iter 90 2352142241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261349138 ↔ P 2352142241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 736706. -/
theorem cell6_meet : iter 37 261349138 = iter 37 2352142241 := by
  decide +kernel
/-- Cell 7 at j = 3544: u = 35 + 3544*256 = 907299, B = 522604306, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 522604306 = 1 ∧ iter 137 4703438753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522604306 ↔ P 4703438753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52319441. -/
theorem cell7_meet : iter 16 522604306 = iter 16 4703438753 := by
  decide +kernel
/-- Cell 8 at j = 3544: u = 419 + 3544*512 = 1814947, B = 1045409554, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1045409554 = 1 ∧ iter 157 9408685985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045409554 ↔ P 9408685985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 78494249. -/
theorem cell8_meet : iter 18 1045409554 = iter 18 9408685985 := by
  decide +kernel
/-- Cell 9 at j = 3544: u = 675 + 3544*1024 = 3629731, B = 2090725138, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2090725138 = 1 ∧ iter 139 18816526241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2090725138 ↔ P 18816526241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 37252433. -/
theorem cell9_meet : iter 28 2090725138 = iter 28 18816526241 := by
  decide +kernel
/-- Cell 10 at j = 3544: u = 163 + 3544*2048 = 7258275, B = 4180766482, arrivals 86/216. -/
theorem cell10_arrivals :
    iter 86 4180766482 = 1 ∧ iter 216 37626898337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4180766482 ↔ P 37626898337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4180766482 = iter 215 37626898337 := by
  decide +kernel
/-- Cell 11 at j = 3544: u = 1187 + 3544*4096 = 14517411, B = 8362028818, arrivals 133/198. -/
theorem cell11_arrivals :
    iter 133 8362028818 = 1 ∧ iter 198 75258259361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8362028818 ↔ P 75258259361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8362028818 ≠ iter k 75258259361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3544: u = 7331 + 3544*8192 = 29039779, B = 16726912786, arrivals 245/245. -/
theorem cell12_arrivals :
    iter 245 16726912786 = 1 ∧ iter 245 150542215073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16726912786 ↔ P 150542215073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 1235. -/
theorem cell12_meet : iter 160 16726912786 = iter 160 150542215073 := by
  decide +kernel
/-- Cell 13 at j = 3544: u = 3235 + 3544*16384 = 58068131, B = 33447243538, arrivals 143/170. -/
theorem cell13_arrivals :
    iter 143 33447243538 = 1 ∧ iter 170 301025191841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33447243538 ↔ P 301025191841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33447243538 ≠ iter k 301025191841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3544: u = 11427 + 3544*32768 = 116141219, B = 66897342226, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 66897342226 = 1 ∧ iter 171 602076080033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66897342226 ↔ P 602076080033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 50343158. -/
theorem cell14_meet : iter 50 66897342226 = iter 50 602076080033 := by
  decide +kernel
/-- Cell 16 at j = 3544: u = 27811 + 3544*131072 = 464546979, B = 267579059986, arrivals 127/203. -/
theorem cell16_arrivals :
    iter 127 267579059986 = 1 ∧ iter 203 2408211539873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267579059986 ↔ P 2408211539873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 267579059986 = iter 202 2408211539873 := by
  decide +kernel
/-- Cell 17 at j = 3544: u = 224419 + 3544*262144 = 929262755, B = 535255346962, arrivals 250/204. -/
theorem cell17_arrivals :
    iter 250 535255346962 = 1 ∧ iter 204 4817298122657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535255346962 ↔ P 4817298122657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 535255346962 = iter 249 4817298122657 := by
  decide +kernel
/-- Cell 18 at j = 3544: u = 93347 + 3544*524288 = 1858170019, B = 1070305931026, arrivals 227/167. -/
theorem cell18_arrivals :
    iter 227 1070305931026 = 1 ∧ iter 167 9632753379233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070305931026 ↔ P 9632753379233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 1070305931026 = iter 226 9632753379233 := by
  decide +kernel
/-- Cell 28 at j = 3544: u = 409824419 + 3544*452984832 = 1605788069027, B = 924933927759634, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 924933927759634 = 1 ∧ iter 218 8324405349836705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924933927759634 ↔ P 8324405349836705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 348026488292. -/
theorem cell28_meet : iter 51 924933927759634 = iter 51 8324405349836705 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3544: [0, 2, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4082770 ≠ iter k 36744929 ∧
    iter k 16334866 ≠ iter k 147013793 ∧
    iter k 8362028818 ≠ iter k 75258259361 ∧
    iter k 33447243538 ≠ iter k 301025191841 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3544
