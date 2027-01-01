set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2741.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2741, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2741 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2741.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2741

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










/-- Cell 0 at j = 2741: u = 0 + 2741*2 = 5482, B = 3157714, arrivals 136/155. -/
theorem cell0_arrivals :
    iter 136 3157714 = 1 ∧ iter 155 28419425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3157714 ↔ P 28419425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3157714 ≠ iter k 28419425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2741: u = 1 + 2741*4 = 10965, B = 6315922, arrivals 170/121. -/
theorem cell1_arrivals :
    iter 170 6315922 = 1 ∧ iter 121 56843297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6315922 ↔ P 56843297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6315922 ≠ iter k 56843297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2741: u = 7 + 2741*8 = 21935, B = 12634642, arrivals 73/306. -/
theorem cell2_arrivals :
    iter 73 12634642 = 1 ∧ iter 306 113711777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12634642 ↔ P 113711777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12634642 ≠ iter k 113711777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2741: u = 11 + 2741*16 = 43867, B = 25267474, arrivals 88/150. -/
theorem cell3_arrivals :
    iter 88 25267474 = 1 ∧ iter 150 227407265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25267474 ↔ P 227407265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 25267474 = iter 149 227407265 := by
  decide +kernel
/-- Cell 4 at j = 2741: u = 19 + 2741*32 = 87731, B = 50533138, arrivals 105/159. -/
theorem cell4_arrivals :
    iter 105 50533138 = 1 ∧ iter 159 454798241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50533138 ↔ P 454798241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50533138 = iter 158 454798241 := by
  decide +kernel
/-- Cell 5 at j = 2741: u = 3 + 2741*64 = 175427, B = 101046034, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 101046034 = 1 ∧ iter 133 909414305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101046034 ↔ P 909414305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 32407796. -/
theorem cell5_meet : iter 27 101046034 = iter 27 909414305 := by
  decide +kernel
/-- Cell 6 at j = 2741: u = 99 + 2741*128 = 350947, B = 202145554, arrivals 310/91. -/
theorem cell6_arrivals :
    iter 310 202145554 = 1 ∧ iter 91 1819309985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202145554 ↔ P 1819309985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 202145554 ≠ iter k 1819309985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2741: u = 35 + 2741*256 = 701731, B = 404197138, arrivals 92/135. -/
theorem cell7_arrivals :
    iter 92 404197138 = 1 ∧ iter 135 3637774241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404197138 ↔ P 3637774241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 404197138 ≠ iter k 3637774241 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2741: u = 419 + 2741*512 = 1403811, B = 808595218, arrivals 109/182. -/
theorem cell8_arrivals :
    iter 109 808595218 = 1 ∧ iter 182 7277356961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808595218 ↔ P 7277356961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 808595218 ≠ iter k 7277356961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2741: u = 675 + 2741*1024 = 2807459, B = 1617096466, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1617096466 = 1 ∧ iter 145 14553868193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1617096466 ↔ P 14553868193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 51223718. -/
theorem cell9_meet : iter 24 1617096466 = iter 24 14553868193 := by
  decide +kernel
/-- Cell 10 at j = 2741: u = 163 + 2741*2048 = 5613731, B = 3233509138, arrivals 230/146. -/
theorem cell10_arrivals :
    iter 230 3233509138 = 1 ∧ iter 146 29101582241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3233509138 ↔ P 29101582241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 3233509138 = iter 229 29101582241 := by
  decide +kernel
/-- Cell 11 at j = 2741: u = 1187 + 2741*4096 = 11228323, B = 6467514130, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6467514130 = 1 ∧ iter 112 58207627169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6467514130 ↔ P 58207627169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 172856747. -/
theorem cell11_meet : iter 29 6467514130 = iter 29 58207627169 := by
  decide +kernel
/-- Cell 12 at j = 2741: u = 7331 + 2741*8192 = 22461603, B = 12937883410, arrivals 159/197. -/
theorem cell12_arrivals :
    iter 159 12937883410 = 1 ∧ iter 197 116440950689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12937883410 ↔ P 116440950689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 12937883410 = iter 196 116440950689 := by
  decide +kernel
/-- Cell 13 at j = 2741: u = 3235 + 2741*16384 = 44911779, B = 25869184786, arrivals 98/133. -/
theorem cell13_arrivals :
    iter 98 25869184786 = 1 ∧ iter 133 232822663073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25869184786 ↔ P 232822663073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25869184786 ≠ iter k 232822663073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2741: u = 11427 + 2741*32768 = 89828515, B = 51741224722, arrivals 134/115. -/
theorem cell14_arrivals :
    iter 134 51741224722 = 1 ∧ iter 115 465671022497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51741224722 ↔ P 465671022497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51741224722 ≠ iter k 465671022497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2741: u = 27811 + 2741*131072 = 359296163, B = 206954589970, arrivals 136/209. -/
theorem cell16_arrivals :
    iter 136 206954589970 = 1 ∧ iter 209 1862591309729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206954589970 ↔ P 1862591309729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 206954589970 ≠ iter k 1862591309729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2741: u = 224419 + 2741*262144 = 718761123, B = 414006406930, arrivals 164/202. -/
theorem cell17_arrivals :
    iter 164 414006406930 = 1 ∧ iter 202 3726057662369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414006406930 ↔ P 3726057662369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 414006406930 = iter 201 3726057662369 := by
  decide +kernel
/-- Cell 18 at j = 2741: u = 93347 + 2741*524288 = 1437166755, B = 827808050962, arrivals 230/211. -/
theorem cell18_arrivals :
    iter 230 827808050962 = 1 ∧ iter 211 7450272458657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827808050962 ↔ P 7450272458657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 827808050962 ≠ iter k 7450272458657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2741: u = 409824419 + 2741*452984832 = 1242041248931, B = 715415759384338, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 715415759384338 = 1 ∧ iter 224 6438741834459041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715415759384338 ↔ P 6438741834459041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 56018148086. -/
theorem cell28_meet : iter 39 715415759384338 = iter 39 6438741834459041 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2741: [0, 1, 2, 6, 7, 8, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3157714 ≠ iter k 28419425 ∧
    iter k 6315922 ≠ iter k 56843297 ∧
    iter k 12634642 ≠ iter k 113711777 ∧
    iter k 202145554 ≠ iter k 1819309985 ∧
    iter k 404197138 ≠ iter k 3637774241 ∧
    iter k 808595218 ≠ iter k 7277356961 ∧
    iter k 25869184786 ≠ iter k 232822663073 ∧
    iter k 51741224722 ≠ iter k 465671022497 ∧
    iter k 206954589970 ≠ iter k 1862591309729 ∧
    iter k 827808050962 ≠ iter k 7450272458657 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2741
