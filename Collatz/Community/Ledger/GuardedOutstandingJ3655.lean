set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3655.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3655, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3655 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3655.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3655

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










/-- Cell 0 at j = 3655: u = 0 + 3655*2 = 7310, B = 4210642, arrivals 87/130. -/
theorem cell0_arrivals :
    iter 87 4210642 = 1 ∧ iter 130 37895777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4210642 ↔ P 37895777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4210642 ≠ iter k 37895777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3655: u = 1 + 3655*4 = 14621, B = 8421778, arrivals 74/88. -/
theorem cell1_arrivals :
    iter 74 8421778 = 1 ∧ iter 88 75796001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8421778 ↔ P 75796001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 8421778 = iter 87 75796001 := by
  decide +kernel
/-- Cell 2 at j = 3655: u = 7 + 3655*8 = 29247, B = 16846354, arrivals 105/178. -/
theorem cell2_arrivals :
    iter 105 16846354 = 1 ∧ iter 178 151617185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16846354 ↔ P 151617185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16846354 ≠ iter k 151617185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3655: u = 11 + 3655*16 = 58491, B = 33690898, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 33690898 = 1 ∧ iter 179 303218081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33690898 ↔ P 303218081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 42788. -/
theorem cell3_meet : iter 54 33690898 = iter 54 303218081 := by
  decide +kernel
/-- Cell 4 at j = 3655: u = 19 + 3655*32 = 116979, B = 67379986, arrivals 142/153. -/
theorem cell4_arrivals :
    iter 142 67379986 = 1 ∧ iter 153 606419873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67379986 ↔ P 606419873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67379986 ≠ iter k 606419873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3655: u = 3 + 3655*64 = 233923, B = 134739730, arrivals 162/108. -/
theorem cell5_arrivals :
    iter 162 134739730 = 1 ∧ iter 108 1212657569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134739730 ↔ P 1212657569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 134739730 = iter 161 1212657569 := by
  decide +kernel
/-- Cell 6 at j = 3655: u = 99 + 3655*128 = 467939, B = 269532946, arrivals 201/163. -/
theorem cell6_arrivals :
    iter 201 269532946 = 1 ∧ iter 163 2425796513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269532946 ↔ P 2425796513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 269532946 = iter 200 2425796513 := by
  decide +kernel
/-- Cell 7 at j = 3655: u = 35 + 3655*256 = 935715, B = 538971922, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 538971922 = 1 ∧ iter 94 4850747297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538971922 ↔ P 4850747297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 189911. -/
theorem cell7_meet : iter 40 538971922 = iter 40 4850747297 := by
  decide +kernel
/-- Cell 8 at j = 3655: u = 419 + 3655*512 = 1871779, B = 1078144786, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1078144786 = 1 ∧ iter 184 9703303073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078144786 ↔ P 9703303073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 8537924. -/
theorem cell8_meet : iter 26 1078144786 = iter 26 9703303073 := by
  decide +kernel
/-- Cell 9 at j = 3655: u = 675 + 3655*1024 = 3743395, B = 2156195602, arrivals 147/112. -/
theorem cell9_arrivals :
    iter 147 2156195602 = 1 ∧ iter 112 19405760417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2156195602 ↔ P 19405760417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2156195602 ≠ iter k 19405760417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3655: u = 163 + 3655*2048 = 7485603, B = 4311707410, arrivals 140/148. -/
theorem cell10_arrivals :
    iter 140 4311707410 = 1 ∧ iter 148 38805366689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4311707410 ↔ P 38805366689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4311707410 = iter 147 38805366689 := by
  decide +kernel
/-- Cell 11 at j = 3655: u = 1187 + 3655*4096 = 14972067, B = 8623910674, arrivals 133/98. -/
theorem cell11_arrivals :
    iter 133 8623910674 = 1 ∧ iter 98 77615196065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8623910674 ↔ P 77615196065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8623910674 ≠ iter k 77615196065 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3655: u = 7331 + 3655*8192 = 29949091, B = 17250676498, arrivals 115/134. -/
theorem cell12_arrivals :
    iter 115 17250676498 = 1 ∧ iter 134 155256088481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17250676498 ↔ P 155256088481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17250676498 ≠ iter k 155256088481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3655: u = 3235 + 3655*16384 = 59886755, B = 34494770962, arrivals 227/170. -/
theorem cell13_arrivals :
    iter 227 34494770962 = 1 ∧ iter 170 310452938657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34494770962 ↔ P 310452938657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34494770962 ≠ iter k 310452938657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3655: u = 11427 + 3655*32768 = 119778467, B = 68992397074, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 68992397074 = 1 ∧ iter 171 620931573665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68992397074 ↔ P 620931573665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 51919778. -/
theorem cell14_meet : iter 50 68992397074 = iter 50 620931573665 := by
  decide +kernel
/-- Cell 16 at j = 3655: u = 27811 + 3655*131072 = 479095971, B = 275959279378, arrivals 103/103. -/
theorem cell16_arrivals :
    iter 103 275959279378 = 1 ∧ iter 103 2483633514401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275959279378 ↔ P 2483633514401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 1382914154. -/
theorem cell16_meet : iter 33 275959279378 = iter 33 2483633514401 := by
  decide +kernel
/-- Cell 17 at j = 3655: u = 224419 + 3655*262144 = 958360739, B = 552015785746, arrivals 220/277. -/
theorem cell17_arrivals :
    iter 220 552015785746 = 1 ∧ iter 277 4968142071713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552015785746 ↔ P 4968142071713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 552015785746 ≠ iter k 4968142071713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3655: u = 93347 + 3655*524288 = 1916365987, B = 1103826808594, arrivals 140/137. -/
theorem cell18_arrivals :
    iter 140 1103826808594 = 1 ∧ iter 137 9934441277345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103826808594 ↔ P 9934441277345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1103826808594 ≠ iter k 9934441277345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3655: u = 409824419 + 3655*452984832 = 1656069385379, B = 953895965978386, arrivals 145/210. -/
theorem cell28_arrivals :
    iter 145 953895965978386 = 1 ∧ iter 210 8585063693805473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953895965978386 ↔ P 8585063693805473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 953895965978386 ≠ iter k 8585063693805473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3655: [0, 2, 4, 9, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4210642 ≠ iter k 37895777 ∧
    iter k 16846354 ≠ iter k 151617185 ∧
    iter k 67379986 ≠ iter k 606419873 ∧
    iter k 2156195602 ≠ iter k 19405760417 ∧
    iter k 8623910674 ≠ iter k 77615196065 ∧
    iter k 17250676498 ≠ iter k 155256088481 ∧
    iter k 34494770962 ≠ iter k 310452938657 ∧
    iter k 552015785746 ≠ iter k 4968142071713 ∧
    iter k 1103826808594 ≠ iter k 9934441277345 ∧
    iter k 953895965978386 ≠ iter k 8585063693805473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3655
