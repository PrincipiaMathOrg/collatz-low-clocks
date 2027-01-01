set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3883.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3883, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3883 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3883.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3883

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










/-- Cell 0 at j = 3883: u = 0 + 3883*2 = 7766, B = 4473298, arrivals 146/81. -/
theorem cell0_arrivals :
    iter 146 4473298 = 1 ∧ iter 81 40259681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4473298 ↔ P 40259681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4473298 ≠ iter k 40259681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3883: u = 1 + 3883*4 = 15533, B = 8947090, arrivals 82/85. -/
theorem cell1_arrivals :
    iter 82 8947090 = 1 ∧ iter 85 80523809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8947090 ↔ P 80523809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8947090 ≠ iter k 80523809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3883: u = 7 + 3883*8 = 31071, B = 17896978, arrivals 83/121. -/
theorem cell2_arrivals :
    iter 83 17896978 = 1 ∧ iter 121 161072801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17896978 ↔ P 161072801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 17896978 = iter 120 161072801 := by
  decide +kernel
/-- Cell 3 at j = 3883: u = 11 + 3883*16 = 62139, B = 35792146, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 35792146 = 1 ∧ iter 111 322129313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35792146 ↔ P 322129313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 1199. -/
theorem cell3_meet : iter 64 35792146 = iter 64 322129313 := by
  decide +kernel
/-- Cell 4 at j = 3883: u = 19 + 3883*32 = 124275, B = 71582482, arrivals 85/226. -/
theorem cell4_arrivals :
    iter 85 71582482 = 1 ∧ iter 226 644242337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71582482 ↔ P 644242337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71582482 ≠ iter k 644242337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3883: u = 3 + 3883*64 = 248515, B = 143144722, arrivals 113/151. -/
theorem cell5_arrivals :
    iter 113 143144722 = 1 ∧ iter 151 1288302497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143144722 ↔ P 1288302497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 143144722 = iter 150 1288302497 := by
  decide +kernel
/-- Cell 6 at j = 3883: u = 99 + 3883*128 = 497123, B = 286342930, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 286342930 = 1 ∧ iter 114 2577086369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286342930 ↔ P 2577086369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 79, value 641. -/
theorem cell6_meet : iter 79 286342930 = iter 79 2577086369 := by
  decide +kernel
/-- Cell 7 at j = 3883: u = 35 + 3883*256 = 994083, B = 572591890, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 572591890 = 1 ∧ iter 91 5153327009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572591890 ↔ P 5153327009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 290201960. -/
theorem cell7_meet : iter 20 572591890 = iter 20 5153327009 := by
  decide +kernel
/-- Cell 8 at j = 3883: u = 419 + 3883*512 = 1988515, B = 1145384722, arrivals 116/173. -/
theorem cell8_arrivals :
    iter 116 1145384722 = 1 ∧ iter 173 10308462497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145384722 ↔ P 10308462497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1145384722 ≠ iter k 10308462497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3883: u = 675 + 3883*1024 = 3976867, B = 2290675474, arrivals 193/93. -/
theorem cell9_arrivals :
    iter 193 2290675474 = 1 ∧ iter 93 20616079265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2290675474 ↔ P 20616079265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2290675474 = iter 192 20616079265 := by
  decide +kernel
/-- Cell 10 at j = 3883: u = 163 + 3883*2048 = 7952547, B = 4580667154, arrivals 91/129. -/
theorem cell10_arrivals :
    iter 91 4580667154 = 1 ∧ iter 129 41226004385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4580667154 ↔ P 41226004385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4580667154 = iter 128 41226004385 := by
  decide +kernel
/-- Cell 11 at j = 3883: u = 1187 + 3883*4096 = 15905955, B = 9161830162, arrivals 157/187. -/
theorem cell11_arrivals :
    iter 157 9161830162 = 1 ∧ iter 187 82456471457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9161830162 ↔ P 82456471457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 9161830162 = iter 186 82456471457 := by
  decide +kernel
/-- Cell 12 at j = 3883: u = 7331 + 3883*8192 = 31816867, B = 18326515474, arrivals 93/234. -/
theorem cell12_arrivals :
    iter 93 18326515474 = 1 ∧ iter 234 164938639265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18326515474 ↔ P 164938639265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18326515474 ≠ iter k 164938639265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3883: u = 3235 + 3883*16384 = 63622307, B = 36646448914, arrivals 159/178. -/
theorem cell13_arrivals :
    iter 159 36646448914 = 1 ∧ iter 178 329818040225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36646448914 ↔ P 329818040225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36646448914 ≠ iter k 329818040225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3883: u = 11427 + 3883*32768 = 127249571, B = 73295752978, arrivals 190/171. -/
theorem cell14_arrivals :
    iter 190 73295752978 = 1 ∧ iter 171 659661776801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73295752978 ↔ P 659661776801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73295752978 ≠ iter k 659661776801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3883: u = 27811 + 3883*131072 = 508980387, B = 293172702994, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 293172702994 = 1 ∧ iter 162 2638554326945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293172702994 ↔ P 2638554326945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 43580288. -/
theorem cell16_meet : iter 46 293172702994 = iter 46 2638554326945 := by
  decide +kernel
/-- Cell 17 at j = 3883: u = 224419 + 3883*262144 = 1018129571, B = 586442632978, arrivals 101/266. -/
theorem cell17_arrivals :
    iter 101 586442632978 = 1 ∧ iter 266 5277983696801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586442632978 ↔ P 5277983696801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 586442632978 ≠ iter k 5277983696801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3883: u = 93347 + 3883*524288 = 2035903651, B = 1172680503058, arrivals 129/164. -/
theorem cell18_arrivals :
    iter 129 1172680503058 = 1 ∧ iter 164 10554124527521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172680503058 ↔ P 10554124527521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1172680503058 ≠ iter k 10554124527521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3883: u = 409824419 + 3883*452984832 = 1759349927075, B = 1013385557995282, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 1013385557995282 = 1 ∧ iter 199 9120470021957537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013385557995282 ↔ P 9120470021957537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 535610063378. -/
theorem cell28_meet : iter 41 1013385557995282 = iter 41 9120470021957537 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3883: [0, 1, 4, 8, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4473298 ≠ iter k 40259681 ∧
    iter k 8947090 ≠ iter k 80523809 ∧
    iter k 71582482 ≠ iter k 644242337 ∧
    iter k 1145384722 ≠ iter k 10308462497 ∧
    iter k 18326515474 ≠ iter k 164938639265 ∧
    iter k 36646448914 ≠ iter k 329818040225 ∧
    iter k 73295752978 ≠ iter k 659661776801 ∧
    iter k 586442632978 ≠ iter k 5277983696801 ∧
    iter k 1172680503058 ≠ iter k 10554124527521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3883
