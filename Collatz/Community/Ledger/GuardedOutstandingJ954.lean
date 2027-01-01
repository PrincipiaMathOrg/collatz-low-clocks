set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 954.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 954, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 954 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 954.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ954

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










/-- Cell 0 at j = 954: u = 0 + 954*2 = 1908, B = 1099090, arrivals 98/117. -/
theorem cell0_arrivals :
    iter 98 1099090 = 1 ∧ iter 117 9891809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099090 ↔ P 9891809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1099090 ≠ iter k 9891809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 954: u = 1 + 954*4 = 3817, B = 2198674, arrivals 137/145. -/
theorem cell1_arrivals :
    iter 137 2198674 = 1 ∧ iter 145 19788065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2198674 ↔ P 19788065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 2198674 = iter 144 19788065 := by
  decide +kernel
/-- Cell 2 at j = 954: u = 7 + 954*8 = 7639, B = 4400146, arrivals 92/84. -/
theorem cell2_arrivals :
    iter 92 4400146 = 1 ∧ iter 84 39601313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4400146 ↔ P 39601313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 4400146 = iter 91 39601313 := by
  decide +kernel
/-- Cell 3 at j = 954: u = 11 + 954*16 = 15275, B = 8798482, arrivals 204/204. -/
theorem cell3_arrivals :
    iter 204 8798482 = 1 ∧ iter 204 79186337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8798482 ↔ P 79186337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 3449. -/
theorem cell3_meet : iter 108 8798482 = iter 108 79186337 := by
  decide +kernel
/-- Cell 4 at j = 954: u = 19 + 954*32 = 30547, B = 17595154, arrivals 102/159. -/
theorem cell4_arrivals :
    iter 102 17595154 = 1 ∧ iter 159 158356385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17595154 ↔ P 158356385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17595154 ≠ iter k 158356385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 954: u = 3 + 954*64 = 61059, B = 35170066, arrivals 84/103. -/
theorem cell5_arrivals :
    iter 84 35170066 = 1 ∧ iter 103 316530593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35170066 ↔ P 316530593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35170066 ≠ iter k 316530593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 954: u = 99 + 954*128 = 122211, B = 70393618, arrivals 69/264. -/
theorem cell6_arrivals :
    iter 69 70393618 = 1 ∧ iter 264 633542561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70393618 ↔ P 633542561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 70393618 ≠ iter k 633542561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 954: u = 35 + 954*256 = 244259, B = 140693266, arrivals 216/170. -/
theorem cell7_arrivals :
    iter 216 140693266 = 1 ∧ iter 170 1266239393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140693266 ↔ P 1266239393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 215, value 2. -/
theorem cell7_meet : iter 215 140693266 = iter 215 1266239393 := by
  decide +kernel
/-- Cell 8 at j = 954: u = 419 + 954*512 = 488867, B = 281587474, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 281587474 = 1 ∧ iter 152 2534287265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281587474 ↔ P 2534287265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 3571895. -/
theorem cell8_meet : iter 38 281587474 = iter 38 2534287265 := by
  decide +kernel
/-- Cell 9 at j = 954: u = 675 + 954*1024 = 977571, B = 563080978, arrivals 210/210. -/
theorem cell9_arrivals :
    iter 210 563080978 = 1 ∧ iter 210 5067728801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563080978 ↔ P 5067728801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 389. -/
theorem cell9_meet : iter 133 563080978 = iter 133 5067728801 := by
  decide +kernel
/-- Cell 10 at j = 954: u = 163 + 954*2048 = 1953955, B = 1125478162, arrivals 108/203. -/
theorem cell10_arrivals :
    iter 108 1125478162 = 1 ∧ iter 203 10129303457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125478162 ↔ P 10129303457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1125478162 ≠ iter k 10129303457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 954: u = 1187 + 954*4096 = 3908771, B = 2251452178, arrivals 147/90. -/
theorem cell11_arrivals :
    iter 147 2251452178 = 1 ∧ iter 90 20263069601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2251452178 ↔ P 20263069601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2251452178 ≠ iter k 20263069601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 954: u = 7331 + 954*8192 = 7822499, B = 4505759506, arrivals 156/167. -/
theorem cell12_arrivals :
    iter 156 4505759506 = 1 ∧ iter 167 40551835553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4505759506 ↔ P 40551835553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4505759506 ≠ iter k 40551835553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 954: u = 3235 + 954*16384 = 15633571, B = 9004936978, arrivals 157/149. -/
theorem cell13_arrivals :
    iter 157 9004936978 = 1 ∧ iter 149 81044432801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9004936978 ↔ P 81044432801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 9004936978 = iter 156 81044432801 := by
  decide +kernel
/-- Cell 14 at j = 954: u = 11427 + 954*32768 = 31272099, B = 18012729106, arrivals 196/215. -/
theorem cell14_arrivals :
    iter 196 18012729106 = 1 ∧ iter 215 162114561953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18012729106 ↔ P 162114561953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18012729106 ≠ iter k 162114561953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 954: u = 27811 + 954*131072 = 125070499, B = 72040607506, arrivals 160/225. -/
theorem cell16_arrivals :
    iter 160 72040607506 = 1 ∧ iter 225 648365467553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72040607506 ↔ P 648365467553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 72040607506 ≠ iter k 648365467553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 954: u = 224419 + 954*262144 = 250309795, B = 144178442002, arrivals 153/145. -/
theorem cell17_arrivals :
    iter 153 144178442002 = 1 ∧ iter 145 1297605978017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144178442002 ↔ P 1297605978017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 144178442002 = iter 152 1297605978017 := by
  decide +kernel
/-- Cell 18 at j = 954: u = 93347 + 954*524288 = 500264099, B = 288152121106, arrivals 238/162. -/
theorem cell18_arrivals :
    iter 238 288152121106 = 1 ∧ iter 162 2593369089953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288152121106 ↔ P 2593369089953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 237, value 2. -/
theorem cell18_meet : iter 237 288152121106 = iter 237 2593369089953 := by
  decide +kernel
/-- Cell 28 at j = 954: u = 409824419 + 954*452984832 = 432557354147, B = 249153035988754, arrivals 151/254. -/
theorem cell28_arrivals :
    iter 151 249153035988754 = 1 ∧ iter 254 2242377323898785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249153035988754 ↔ P 2242377323898785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 249153035988754 ≠ iter k 2242377323898785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 954: [0, 4, 5, 6, 10, 11, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1099090 ≠ iter k 9891809 ∧
    iter k 17595154 ≠ iter k 158356385 ∧
    iter k 35170066 ≠ iter k 316530593 ∧
    iter k 70393618 ≠ iter k 633542561 ∧
    iter k 1125478162 ≠ iter k 10129303457 ∧
    iter k 2251452178 ≠ iter k 20263069601 ∧
    iter k 4505759506 ≠ iter k 40551835553 ∧
    iter k 18012729106 ≠ iter k 162114561953 ∧
    iter k 72040607506 ≠ iter k 648365467553 ∧
    iter k 249153035988754 ≠ iter k 2242377323898785 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ954
