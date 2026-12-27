set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3399.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3399, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3399 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3399.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3399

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










/-- Cell 0 at j = 3399: u = 0 + 3399*2 = 6798, B = 3915730, arrivals 187/103. -/
theorem cell0_arrivals :
    iter 187 3915730 = 1 ∧ iter 103 35241569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3915730 ↔ P 35241569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 3915730 = iter 186 35241569 := by
  decide +kernel
/-- Cell 1 at j = 3399: u = 1 + 3399*4 = 13597, B = 7831954, arrivals 34/131. -/
theorem cell1_arrivals :
    iter 34 7831954 = 1 ∧ iter 131 70487585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7831954 ↔ P 70487585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7831954 ≠ iter k 70487585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3399: u = 7 + 3399*8 = 27199, B = 15666706, arrivals 132/143. -/
theorem cell2_arrivals :
    iter 132 15666706 = 1 ∧ iter 143 141000353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15666706 ↔ P 141000353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15666706 ≠ iter k 141000353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3399: u = 11 + 3399*16 = 54395, B = 31331602, arrivals 144/106. -/
theorem cell3_arrivals :
    iter 144 31331602 = 1 ∧ iter 106 281984417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31331602 ↔ P 281984417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 31331602 = iter 143 281984417 := by
  decide +kernel
/-- Cell 4 at j = 3399: u = 19 + 3399*32 = 108787, B = 62661394, arrivals 107/156. -/
theorem cell4_arrivals :
    iter 107 62661394 = 1 ∧ iter 156 563952545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62661394 ↔ P 563952545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62661394 ≠ iter k 563952545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3399: u = 3 + 3399*64 = 217539, B = 125302546, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 125302546 = 1 ∧ iter 108 1127722913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125302546 ↔ P 1127722913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 38. -/
theorem cell5_meet : iter 93 125302546 = iter 93 1127722913 := by
  decide +kernel
/-- Cell 6 at j = 3399: u = 99 + 3399*128 = 435171, B = 250658578, arrivals 136/147. -/
theorem cell6_arrivals :
    iter 136 250658578 = 1 ∧ iter 147 2255927201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250658578 ↔ P 2255927201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250658578 ≠ iter k 2255927201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3399: u = 35 + 3399*256 = 870179, B = 501223186, arrivals 110/72. -/
theorem cell7_arrivals :
    iter 110 501223186 = 1 ∧ iter 72 4511008673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501223186 ↔ P 4511008673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 501223186 = iter 109 4511008673 := by
  decide +kernel
/-- Cell 8 at j = 3399: u = 419 + 3399*512 = 1740707, B = 1002647314, arrivals 149/138. -/
theorem cell8_arrivals :
    iter 149 1002647314 = 1 ∧ iter 138 9023825825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002647314 ↔ P 9023825825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1002647314 ≠ iter k 9023825825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3399: u = 675 + 3399*1024 = 3481251, B = 2005200658, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 2005200658 = 1 ∧ iter 150 18046805921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2005200658 ↔ P 18046805921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 33572. -/
theorem cell9_meet : iter 65 2005200658 = iter 65 18046805921 := by
  decide +kernel
/-- Cell 10 at j = 3399: u = 163 + 3399*2048 = 6961315, B = 4009717522, arrivals 216/216. -/
theorem cell10_arrivals :
    iter 216 4009717522 = 1 ∧ iter 216 36087457697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4009717522 ↔ P 36087457697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 4205. -/
theorem cell10_meet : iter 153 4009717522 = iter 153 36087457697 := by
  decide +kernel
/-- Cell 11 at j = 3399: u = 1187 + 3399*4096 = 13923491, B = 8019930898, arrivals 141/152. -/
theorem cell11_arrivals :
    iter 141 8019930898 = 1 ∧ iter 152 72179378081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8019930898 ↔ P 72179378081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8019930898 ≠ iter k 72179378081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3399: u = 7331 + 3399*8192 = 27851939, B = 16042716946, arrivals 115/199. -/
theorem cell12_arrivals :
    iter 115 16042716946 = 1 ∧ iter 199 144384452513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16042716946 ↔ P 144384452513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16042716946 = iter 198 144384452513 := by
  decide +kernel
/-- Cell 13 at j = 3399: u = 3235 + 3399*16384 = 55692451, B = 32078851858, arrivals 165/200. -/
theorem cell13_arrivals :
    iter 165 32078851858 = 1 ∧ iter 200 288709666721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32078851858 ↔ P 288709666721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32078851858 ≠ iter k 288709666721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3399: u = 11427 + 3399*32768 = 111389859, B = 64160558866, arrivals 144/228. -/
theorem cell14_arrivals :
    iter 144 64160558866 = 1 ∧ iter 228 577445029793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64160558866 ↔ P 577445029793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 64160558866 = iter 227 577445029793 := by
  decide +kernel
/-- Cell 16 at j = 3399: u = 27811 + 3399*131072 = 445541539, B = 256631926546, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 256631926546 = 1 ∧ iter 176 2309687338913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256631926546 ↔ P 2309687338913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 9766010774. -/
theorem cell16_meet : iter 38 256631926546 = iter 38 2309687338913 := by
  decide +kernel
/-- Cell 17 at j = 3399: u = 224419 + 3399*262144 = 891251875, B = 513361080082, arrivals 158/150. -/
theorem cell17_arrivals :
    iter 158 513361080082 = 1 ∧ iter 150 4620249720737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513361080082 ↔ P 4620249720737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 513361080082 = iter 157 4620249720737 := by
  decide +kernel
/-- Cell 18 at j = 3399: u = 93347 + 3399*524288 = 1782148259, B = 1026517397266, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1026517397266 = 1 ∧ iter 148 9238656575393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026517397266 ↔ P 9238656575393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 1611191. -/
theorem cell18_meet : iter 70 1026517397266 = iter 70 9238656575393 := by
  decide +kernel
/-- Cell 28 at j = 3399: u = 409824419 + 3399*452984832 = 1540105268387, B = 887100634590994, arrivals 153/153. -/
theorem cell28_arrivals :
    iter 153 887100634590994 = 1 ∧ iter 153 7983905711318945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887100634590994 ↔ P 7983905711318945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 4834604. -/
theorem cell28_meet : iter 75 887100634590994 = iter 75 7983905711318945 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3399: [1, 2, 4, 6, 8, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7831954 ≠ iter k 70487585 ∧
    iter k 15666706 ≠ iter k 141000353 ∧
    iter k 62661394 ≠ iter k 563952545 ∧
    iter k 250658578 ≠ iter k 2255927201 ∧
    iter k 1002647314 ≠ iter k 9023825825 ∧
    iter k 8019930898 ≠ iter k 72179378081 ∧
    iter k 32078851858 ≠ iter k 288709666721 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3399
