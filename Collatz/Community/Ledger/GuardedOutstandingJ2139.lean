set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2139.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2139, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2139 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2139.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2139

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










/-- Cell 0 at j = 2139: u = 0 + 2139*2 = 4278, B = 2464210, arrivals 126/96. -/
theorem cell0_arrivals :
    iter 126 2464210 = 1 ∧ iter 96 22177889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2464210 ↔ P 22177889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2464210 = iter 125 22177889 := by
  decide +kernel
/-- Cell 1 at j = 2139: u = 1 + 2139*4 = 8557, B = 4928914, arrivals 97/59. -/
theorem cell1_arrivals :
    iter 97 4928914 = 1 ∧ iter 59 44360225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4928914 ↔ P 44360225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 4928914 = iter 96 44360225 := by
  decide +kernel
/-- Cell 2 at j = 2139: u = 7 + 2139*8 = 17119, B = 9860626, arrivals 128/101. -/
theorem cell2_arrivals :
    iter 128 9860626 = 1 ∧ iter 101 88745633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9860626 ↔ P 88745633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9860626 ≠ iter k 88745633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2139: u = 11 + 2139*16 = 34235, B = 19719442, arrivals 99/229. -/
theorem cell3_arrivals :
    iter 99 19719442 = 1 ∧ iter 229 177474977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19719442 ↔ P 177474977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 228, value 2. -/
theorem cell3_meet : iter 228 19719442 = iter 228 177474977 := by
  decide +kernel
/-- Cell 4 at j = 2139: u = 19 + 2139*32 = 68467, B = 39437074, arrivals 138/130. -/
theorem cell4_arrivals :
    iter 138 39437074 = 1 ∧ iter 130 354933665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39437074 ↔ P 354933665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 39437074 = iter 137 354933665 := by
  decide +kernel
/-- Cell 5 at j = 2139: u = 3 + 2139*64 = 136899, B = 78853906, arrivals 204/115. -/
theorem cell5_arrivals :
    iter 204 78853906 = 1 ∧ iter 115 709685153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78853906 ↔ P 709685153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78853906 ≠ iter k 709685153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2139: u = 99 + 2139*128 = 273891, B = 157761298, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 157761298 = 1 ∧ iter 148 1419851681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157761298 ↔ P 1419851681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 75896534. -/
theorem cell6_meet : iter 28 157761298 = iter 28 1419851681 := by
  decide +kernel
/-- Cell 7 at j = 2139: u = 35 + 2139*256 = 547619, B = 315428626, arrivals 122/133. -/
theorem cell7_arrivals :
    iter 122 315428626 = 1 ∧ iter 133 2838857633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315428626 ↔ P 2838857633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 315428626 ≠ iter k 2838857633 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2139: u = 419 + 2139*512 = 1095587, B = 631058194, arrivals 115/150. -/
theorem cell8_arrivals :
    iter 115 631058194 = 1 ∧ iter 150 5679523745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631058194 ↔ P 5679523745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 631058194 ≠ iter k 5679523745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2139: u = 675 + 2139*1024 = 2191011, B = 1262022418, arrivals 78/235. -/
theorem cell9_arrivals :
    iter 78 1262022418 = 1 ∧ iter 235 11358201761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262022418 ↔ P 11358201761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1262022418 ≠ iter k 11358201761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2139: u = 163 + 2139*2048 = 4380835, B = 2523361042, arrivals 136/106. -/
theorem cell10_arrivals :
    iter 136 2523361042 = 1 ∧ iter 106 22710249377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2523361042 ↔ P 22710249377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2523361042 = iter 135 22710249377 := by
  decide +kernel
/-- Cell 11 at j = 2139: u = 1187 + 2139*4096 = 8762531, B = 5047217938, arrivals 121/164. -/
theorem cell11_arrivals :
    iter 121 5047217938 = 1 ∧ iter 164 45424961441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5047217938 ↔ P 45424961441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5047217938 ≠ iter k 45424961441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2139: u = 7331 + 2139*8192 = 17530019, B = 10097291026, arrivals 154/238. -/
theorem cell12_arrivals :
    iter 154 10097291026 = 1 ∧ iter 238 90875619233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10097291026 ↔ P 90875619233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 237, value 2. -/
theorem cell12_meet : iter 237 10097291026 = iter 237 90875619233 := by
  decide +kernel
/-- Cell 13 at j = 2139: u = 3235 + 2139*16384 = 35048611, B = 20188000018, arrivals 139/250. -/
theorem cell13_arrivals :
    iter 139 20188000018 = 1 ∧ iter 250 181692000161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20188000018 ↔ P 181692000161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20188000018 ≠ iter k 181692000161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2139: u = 11427 + 2139*32768 = 70102179, B = 40378855186, arrivals 194/251. -/
theorem cell14_arrivals :
    iter 194 40378855186 = 1 ∧ iter 251 363409696673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40378855186 ↔ P 363409696673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40378855186 ≠ iter k 363409696673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2139: u = 27811 + 2139*131072 = 280390819, B = 161505111826, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 161505111826 = 1 ∧ iter 131 1453546006433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161505111826 ↔ P 1453546006433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 319743299. -/
theorem cell16_meet : iter 28 161505111826 = iter 28 1453546006433 := by
  decide +kernel
/-- Cell 17 at j = 2139: u = 224419 + 2139*262144 = 560950435, B = 323107450642, arrivals 243/197. -/
theorem cell17_arrivals :
    iter 243 323107450642 = 1 ∧ iter 197 2907967055777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323107450642 ↔ P 2907967055777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 323107450642 = iter 242 2907967055777 := by
  decide +kernel
/-- Cell 18 at j = 2139: u = 93347 + 2139*524288 = 1121545379, B = 646010138386, arrivals 114/163. -/
theorem cell18_arrivals :
    iter 114 646010138386 = 1 ∧ iter 163 5814091245473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646010138386 ↔ P 5814091245473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 646010138386 ≠ iter k 5814091245473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2139: u = 409824419 + 2139*452984832 = 969344380067, B = 558342362918674, arrivals 184/217. -/
theorem cell28_arrivals :
    iter 184 558342362918674 = 1 ∧ iter 217 5025081266268065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558342362918674 ↔ P 5025081266268065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 558342362918674 ≠ iter k 5025081266268065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2139: [2, 5, 7, 8, 9, 11, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9860626 ≠ iter k 88745633 ∧
    iter k 78853906 ≠ iter k 709685153 ∧
    iter k 315428626 ≠ iter k 2838857633 ∧
    iter k 631058194 ≠ iter k 5679523745 ∧
    iter k 1262022418 ≠ iter k 11358201761 ∧
    iter k 5047217938 ≠ iter k 45424961441 ∧
    iter k 20188000018 ≠ iter k 181692000161 ∧
    iter k 40378855186 ≠ iter k 363409696673 ∧
    iter k 646010138386 ≠ iter k 5814091245473 ∧
    iter k 558342362918674 ≠ iter k 5025081266268065 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2139
