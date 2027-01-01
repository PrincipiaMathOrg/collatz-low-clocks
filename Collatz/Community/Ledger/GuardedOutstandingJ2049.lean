set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2049.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2049, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2049 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2049.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2049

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










/-- Cell 0 at j = 2049: u = 0 + 2049*2 = 4098, B = 2360530, arrivals 69/153. -/
theorem cell0_arrivals :
    iter 69 2360530 = 1 ∧ iter 153 21244769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2360530 ↔ P 21244769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2360530 = iter 152 21244769 := by
  decide +kernel
/-- Cell 1 at j = 2049: u = 1 + 2049*4 = 8197, B = 4721554, arrivals 70/116. -/
theorem cell1_arrivals :
    iter 70 4721554 = 1 ∧ iter 116 42493985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4721554 ↔ P 42493985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4721554 = iter 115 42493985 := by
  decide +kernel
/-- Cell 2 at j = 2049: u = 7 + 2049*8 = 16399, B = 9445906, arrivals 174/101. -/
theorem cell2_arrivals :
    iter 174 9445906 = 1 ∧ iter 101 85013153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9445906 ↔ P 85013153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9445906 ≠ iter k 85013153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2049: u = 11 + 2049*16 = 32795, B = 18890002, arrivals 129/232. -/
theorem cell3_arrivals :
    iter 129 18890002 = 1 ∧ iter 232 170010017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18890002 ↔ P 170010017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18890002 ≠ iter k 170010017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2049: u = 19 + 2049*32 = 65587, B = 37778194, arrivals 157/111. -/
theorem cell4_arrivals :
    iter 157 37778194 = 1 ∧ iter 111 340003745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37778194 ↔ P 340003745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 37778194 = iter 156 340003745 := by
  decide +kernel
/-- Cell 5 at j = 2049: u = 3 + 2049*64 = 131139, B = 75536146, arrivals 177/177. -/
theorem cell5_arrivals :
    iter 177 75536146 = 1 ∧ iter 177 679825313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75536146 ↔ P 679825313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 290. -/
theorem cell5_meet : iter 102 75536146 = iter 102 679825313 := by
  decide +kernel
/-- Cell 6 at j = 2049: u = 99 + 2049*128 = 262371, B = 151125778, arrivals 178/243. -/
theorem cell6_arrivals :
    iter 178 151125778 = 1 ∧ iter 243 1360132001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151125778 ↔ P 1360132001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 151125778 ≠ iter k 1360132001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2049: u = 35 + 2049*256 = 524579, B = 302157586, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 302157586 = 1 ∧ iter 114 2719418273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302157586 ↔ P 2719418273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 45374816. -/
theorem cell7_meet : iter 17 302157586 = iter 17 2719418273 := by
  decide +kernel
/-- Cell 8 at j = 2049: u = 419 + 2049*512 = 1049507, B = 604516114, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 604516114 = 1 ∧ iter 180 5440645025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604516114 ↔ P 5440645025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 290. -/
theorem cell8_meet : iter 105 604516114 = iter 105 5440645025 := by
  decide +kernel
/-- Cell 9 at j = 2049: u = 675 + 2049*1024 = 2098851, B = 1208938258, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1208938258 = 1 ∧ iter 127 10880444321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208938258 ↔ P 10880444321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 114884264. -/
theorem cell9_meet : iter 24 1208938258 = iter 24 10880444321 := by
  decide +kernel
/-- Cell 10 at j = 2049: u = 163 + 2049*2048 = 4196515, B = 2417192722, arrivals 163/201. -/
theorem cell10_arrivals :
    iter 163 2417192722 = 1 ∧ iter 201 21754734497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2417192722 ↔ P 21754734497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 2417192722 = iter 200 21754734497 := by
  decide +kernel
/-- Cell 11 at j = 2049: u = 1187 + 2049*4096 = 8393891, B = 4834881298, arrivals 178/129. -/
theorem cell11_arrivals :
    iter 178 4834881298 = 1 ∧ iter 129 43513931681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4834881298 ↔ P 43513931681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4834881298 ≠ iter k 43513931681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2049: u = 7331 + 2049*8192 = 16792739, B = 9672617746, arrivals 111/165. -/
theorem cell12_arrivals :
    iter 111 9672617746 = 1 ∧ iter 165 87053559713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9672617746 ↔ P 87053559713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 9672617746 = iter 164 87053559713 := by
  decide +kernel
/-- Cell 13 at j = 2049: u = 3235 + 2049*16384 = 33574051, B = 19338653458, arrivals 204/185. -/
theorem cell13_arrivals :
    iter 204 19338653458 = 1 ∧ iter 185 174047881121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19338653458 ↔ P 174047881121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19338653458 ≠ iter k 174047881121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2049: u = 11427 + 2049*32768 = 67153059, B = 38680162066, arrivals 159/129. -/
theorem cell14_arrivals :
    iter 159 38680162066 = 1 ∧ iter 129 348121458593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38680162066 ↔ P 348121458593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 158, value 2. -/
theorem cell14_meet : iter 158 38680162066 = iter 158 348121458593 := by
  decide +kernel
/-- Cell 16 at j = 2049: u = 27811 + 2049*131072 = 268594339, B = 154710339346, arrivals 253/207. -/
theorem cell16_arrivals :
    iter 253 154710339346 = 1 ∧ iter 207 1392393054113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154710339346 ↔ P 1392393054113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 252, value 2. -/
theorem cell16_meet : iter 252 154710339346 = iter 252 1392393054113 := by
  decide +kernel
/-- Cell 17 at j = 2049: u = 224419 + 2049*262144 = 537357475, B = 309517905682, arrivals 246/189. -/
theorem cell17_arrivals :
    iter 246 309517905682 = 1 ∧ iter 189 2785661151137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309517905682 ↔ P 2785661151137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 309517905682 ≠ iter k 2785661151137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2049: u = 93347 + 2049*524288 = 1074359459, B = 618831048466, arrivals 201/209. -/
theorem cell18_arrivals :
    iter 201 618831048466 = 1 ∧ iter 209 5569479436193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618831048466 ↔ P 5569479436193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 618831048466 = iter 208 5569479436193 := by
  decide +kernel
/-- Cell 28 at j = 2049: u = 409824419 + 2049*452984832 = 928575745187, B = 534859629227794, arrivals 176/271. -/
theorem cell28_arrivals :
    iter 176 534859629227794 = 1 ∧ iter 271 4813736663050145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534859629227794 ↔ P 4813736663050145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 534859629227794 ≠ iter k 4813736663050145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2049: [2, 3, 6, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9445906 ≠ iter k 85013153 ∧
    iter k 18890002 ≠ iter k 170010017 ∧
    iter k 151125778 ≠ iter k 1360132001 ∧
    iter k 4834881298 ≠ iter k 43513931681 ∧
    iter k 19338653458 ≠ iter k 174047881121 ∧
    iter k 309517905682 ≠ iter k 2785661151137 ∧
    iter k 534859629227794 ≠ iter k 4813736663050145 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2049
