set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3073.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3073, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3073 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3073.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3073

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










/-- Cell 0 at j = 3073: u = 0 + 3073*2 = 6146, B = 3540178, arrivals 52/236. -/
theorem cell0_arrivals :
    iter 52 3540178 = 1 ∧ iter 236 31861601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3540178 ↔ P 31861601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 235, value 2. -/
theorem cell0_meet : iter 235 3540178 = iter 235 31861601 := by
  decide +kernel
/-- Cell 1 at j = 3073: u = 1 + 3073*4 = 12293, B = 7080850, arrivals 53/88. -/
theorem cell1_arrivals :
    iter 53 7080850 = 1 ∧ iter 88 63727649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7080850 ↔ P 63727649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7080850 ≠ iter k 63727649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3073: u = 7 + 3073*8 = 24591, B = 14164498, arrivals 192/192. -/
theorem cell2_arrivals :
    iter 192 14164498 = 1 ∧ iter 192 127480481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14164498 ↔ P 127480481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 46154. -/
theorem cell2_meet : iter 78 14164498 = iter 78 127480481 := by
  decide +kernel
/-- Cell 3 at j = 3073: u = 11 + 3073*16 = 49179, B = 28327186, arrivals 174/193. -/
theorem cell3_arrivals :
    iter 174 28327186 = 1 ∧ iter 193 254944673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28327186 ↔ P 254944673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28327186 ≠ iter k 254944673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3073: u = 19 + 3073*32 = 98355, B = 56652562, arrivals 156/91. -/
theorem cell4_arrivals :
    iter 156 56652562 = 1 ∧ iter 91 509873057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56652562 ↔ P 509873057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56652562 ≠ iter k 509873057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3073: u = 3 + 3073*64 = 196675, B = 113284882, arrivals 92/157. -/
theorem cell5_arrivals :
    iter 92 113284882 = 1 ∧ iter 157 1019563937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113284882 ↔ P 1019563937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113284882 ≠ iter k 1019563937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3073: u = 99 + 3073*128 = 393443, B = 226623250, arrivals 93/196. -/
theorem cell6_arrivals :
    iter 93 226623250 = 1 ∧ iter 196 2039609249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226623250 ↔ P 2039609249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 226623250 ≠ iter k 2039609249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3073: u = 35 + 3073*256 = 786723, B = 453152530, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 453152530 = 1 ∧ iter 94 4078372769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453152530 ↔ P 4078372769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 68049632. -/
theorem cell7_meet : iter 17 453152530 = iter 17 4078372769 := by
  decide +kernel
/-- Cell 8 at j = 3073: u = 419 + 3073*512 = 1573795, B = 906506002, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 906506002 = 1 ∧ iter 114 8158554017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906506002 ↔ P 8158554017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 122654837. -/
theorem cell8_meet : iter 33 906506002 = iter 33 8158554017 := by
  decide +kernel
/-- Cell 9 at j = 3073: u = 675 + 3073*1024 = 3147427, B = 1812918034, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1812918034 = 1 ∧ iter 96 16316262305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812918034 ↔ P 16316262305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 172279892. -/
theorem cell9_meet : iter 24 1812918034 = iter 24 16316262305 := by
  decide +kernel
/-- Cell 10 at j = 3073: u = 163 + 3073*2048 = 6293667, B = 3625152274, arrivals 154/257. -/
theorem cell10_arrivals :
    iter 154 3625152274 = 1 ∧ iter 257 32626370465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3625152274 ↔ P 32626370465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3625152274 ≠ iter k 32626370465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3073: u = 1187 + 3073*4096 = 12588195, B = 7250800402, arrivals 182/163. -/
theorem cell11_arrivals :
    iter 182 7250800402 = 1 ∧ iter 163 65257203617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7250800402 ↔ P 65257203617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7250800402 ≠ iter k 65257203617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3073: u = 7331 + 3073*8192 = 25181347, B = 14504455954, arrivals 156/129. -/
theorem cell12_arrivals :
    iter 156 14504455954 = 1 ∧ iter 129 130540103585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14504455954 ↔ P 130540103585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14504455954 ≠ iter k 130540103585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3073: u = 3235 + 3073*16384 = 50351267, B = 29002329874, arrivals 119/127. -/
theorem cell13_arrivals :
    iter 119 29002329874 = 1 ∧ iter 127 261020968865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29002329874 ↔ P 261020968865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 29002329874 = iter 126 261020968865 := by
  decide +kernel
/-- Cell 14 at j = 3073: u = 11427 + 3073*32768 = 100707491, B = 58007514898, arrivals 120/185. -/
theorem cell14_arrivals :
    iter 120 58007514898 = 1 ∧ iter 185 522067634081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58007514898 ↔ P 522067634081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58007514898 ≠ iter k 522067634081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3073: u = 27811 + 3073*131072 = 402812067, B = 232019750674, arrivals 168/182. -/
theorem cell16_arrivals :
    iter 168 232019750674 = 1 ∧ iter 182 2088177756065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232019750674 ↔ P 2088177756065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 232019750674 = iter 181 2088177756065 := by
  decide +kernel
/-- Cell 17 at j = 3073: u = 224419 + 3073*262144 = 805792931, B = 464136728338, arrivals 183/183. -/
theorem cell17_arrivals :
    iter 183 464136728338 = 1 ∧ iter 183 4177230555041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464136728338 ↔ P 4177230555041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 8298011. -/
theorem cell17_meet : iter 76 464136728338 = iter 76 4177230555041 := by
  decide +kernel
/-- Cell 18 at j = 3073: u = 93347 + 3073*524288 = 1611230371, B = 928068693778, arrivals 189/184. -/
theorem cell18_arrivals :
    iter 189 928068693778 = 1 ∧ iter 184 8352618244001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928068693778 ↔ P 8352618244001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 928068693778 ≠ iter k 8352618244001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3073: u = 409824419 + 3073*452984832 = 1392432213155, B = 802040954777362, arrivals 213/175. -/
theorem cell28_arrivals :
    iter 213 802040954777362 = 1 ∧ iter 175 7218368592996257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802040954777362 ↔ P 7218368592996257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 802040954777362 = iter 212 7218368592996257 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3073: [1, 3, 4, 5, 6, 10, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7080850 ≠ iter k 63727649 ∧
    iter k 28327186 ≠ iter k 254944673 ∧
    iter k 56652562 ≠ iter k 509873057 ∧
    iter k 113284882 ≠ iter k 1019563937 ∧
    iter k 226623250 ≠ iter k 2039609249 ∧
    iter k 3625152274 ≠ iter k 32626370465 ∧
    iter k 7250800402 ≠ iter k 65257203617 ∧
    iter k 14504455954 ≠ iter k 130540103585 ∧
    iter k 58007514898 ≠ iter k 522067634081 ∧
    iter k 928068693778 ≠ iter k 8352618244001 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3073
