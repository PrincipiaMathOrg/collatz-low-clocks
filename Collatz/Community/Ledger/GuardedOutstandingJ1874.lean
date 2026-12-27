set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1874.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1874, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1874 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1874.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1874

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










/-- Cell 0 at j = 1874: u = 0 + 1874*2 = 3748, B = 2158930, arrivals 137/129. -/
theorem cell0_arrivals :
    iter 137 2158930 = 1 ∧ iter 129 19430369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2158930 ↔ P 19430369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2158930 = iter 136 19430369 := by
  decide +kernel
/-- Cell 1 at j = 1874: u = 1 + 1874*4 = 7497, B = 4318354, arrivals 157/111. -/
theorem cell1_arrivals :
    iter 157 4318354 = 1 ∧ iter 111 38865185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4318354 ↔ P 38865185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4318354 = iter 156 38865185 := by
  decide +kernel
/-- Cell 2 at j = 1874: u = 7 + 1874*8 = 14999, B = 8639506, arrivals 131/158. -/
theorem cell2_arrivals :
    iter 131 8639506 = 1 ∧ iter 158 77755553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8639506 ↔ P 77755553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8639506 ≠ iter k 77755553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1874: u = 11 + 1874*16 = 29995, B = 17277202, arrivals 67/83. -/
theorem cell3_arrivals :
    iter 67 17277202 = 1 ∧ iter 83 155494817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17277202 ↔ P 155494817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 2. -/
theorem cell3_meet : iter 82 17277202 = iter 82 155494817 := by
  decide +kernel
/-- Cell 4 at j = 1874: u = 19 + 1874*32 = 59987, B = 34552594, arrivals 141/133. -/
theorem cell4_arrivals :
    iter 141 34552594 = 1 ∧ iter 133 310973345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34552594 ↔ P 310973345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 34552594 = iter 140 310973345 := by
  decide +kernel
/-- Cell 5 at j = 1874: u = 3 + 1874*64 = 119939, B = 69084946, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 69084946 = 1 ∧ iter 134 621764513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69084946 ↔ P 621764513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 22157138. -/
theorem cell5_meet : iter 27 69084946 = iter 27 621764513 := by
  decide +kernel
/-- Cell 6 at j = 1874: u = 99 + 1874*128 = 239971, B = 138223378, arrivals 135/227. -/
theorem cell6_arrivals :
    iter 135 138223378 = 1 ∧ iter 227 1244010401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138223378 ↔ P 1244010401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 226, value 2. -/
theorem cell6_meet : iter 226 138223378 = iter 226 1244010401 := by
  decide +kernel
/-- Cell 7 at j = 1874: u = 35 + 1874*256 = 479779, B = 276352786, arrivals 90/71. -/
theorem cell7_arrivals :
    iter 90 276352786 = 1 ∧ iter 71 2487175073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276352786 ↔ P 2487175073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 276352786 ≠ iter k 2487175073 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1874: u = 419 + 1874*512 = 959907, B = 552906514, arrivals 210/210. -/
theorem cell8_arrivals :
    iter 210 552906514 = 1 ∧ iter 210 4976158625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552906514 ↔ P 4976158625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 93408329. -/
theorem cell8_meet : iter 20 552906514 = iter 20 4976158625 := by
  decide +kernel
/-- Cell 9 at j = 1874: u = 675 + 1874*1024 = 1919651, B = 1105719058, arrivals 192/165. -/
theorem cell9_arrivals :
    iter 192 1105719058 = 1 ∧ iter 165 9951471521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105719058 ↔ P 9951471521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1105719058 ≠ iter k 9951471521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1874: u = 163 + 1874*2048 = 3838115, B = 2210754322, arrivals 212/185. -/
theorem cell10_arrivals :
    iter 212 2210754322 = 1 ∧ iter 185 19896788897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2210754322 ↔ P 19896788897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2210754322 ≠ iter k 19896788897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1874: u = 1187 + 1874*4096 = 7677091, B = 4422004498, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4422004498 = 1 ∧ iter 159 39798040481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4422004498 ↔ P 39798040481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 114, value 335. -/
theorem cell11_meet : iter 114 4422004498 = iter 114 39798040481 := by
  decide +kernel
/-- Cell 12 at j = 1874: u = 7331 + 1874*8192 = 15359139, B = 8846864146, arrivals 168/176. -/
theorem cell12_arrivals :
    iter 168 8846864146 = 1 ∧ iter 176 79621777313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8846864146 ↔ P 79621777313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 8846864146 = iter 175 79621777313 := by
  decide +kernel
/-- Cell 13 at j = 1874: u = 3235 + 1874*16384 = 30706851, B = 17687146258, arrivals 96/96. -/
theorem cell13_arrivals :
    iter 96 17687146258 = 1 ∧ iter 96 159184316321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17687146258 ↔ P 159184316321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 55523. -/
theorem cell13_meet : iter 69 17687146258 = iter 69 159184316321 := by
  decide +kernel
/-- Cell 14 at j = 1874: u = 11427 + 1874*32768 = 61418659, B = 35377147666, arrivals 189/281. -/
theorem cell14_arrivals :
    iter 189 35377147666 = 1 ∧ iter 281 318394328993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35377147666 ↔ P 318394328993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 280, value 2. -/
theorem cell14_meet : iter 280 35377147666 = iter 280 318394328993 := by
  decide +kernel
/-- Cell 16 at j = 1874: u = 27811 + 1874*131072 = 245656739, B = 141498281746, arrivals 172/237. -/
theorem cell16_arrivals :
    iter 172 141498281746 = 1 ∧ iter 237 1273484535713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141498281746 ↔ P 1273484535713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 141498281746 ≠ iter k 1273484535713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1874: u = 224419 + 1874*262144 = 491482275, B = 283093790482, arrivals 238/233. -/
theorem cell17_arrivals :
    iter 238 283093790482 = 1 ∧ iter 233 2547844114337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283093790482 ↔ P 2547844114337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 283093790482 ≠ iter k 2547844114337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1874: u = 93347 + 1874*524288 = 982609059, B = 565982818066, arrivals 239/250. -/
theorem cell18_arrivals :
    iter 239 565982818066 = 1 ∧ iter 250 5093845362593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565982818066 ↔ P 5093845362593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 565982818066 ≠ iter k 5093845362593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1874: u = 409824419 + 1874*452984832 = 849303399587, B = 489198758162194, arrivals 155/263. -/
theorem cell28_arrivals :
    iter 155 489198758162194 = 1 ∧ iter 263 4402788823459745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489198758162194 ↔ P 4402788823459745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 262, value 2. -/
theorem cell28_meet : iter 262 489198758162194 = iter 262 4402788823459745 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1874: [2, 7, 9, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8639506 ≠ iter k 77755553 ∧
    iter k 276352786 ≠ iter k 2487175073 ∧
    iter k 1105719058 ≠ iter k 9951471521 ∧
    iter k 2210754322 ≠ iter k 19896788897 ∧
    iter k 141498281746 ≠ iter k 1273484535713 ∧
    iter k 283093790482 ≠ iter k 2547844114337 ∧
    iter k 565982818066 ≠ iter k 5093845362593 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1874
