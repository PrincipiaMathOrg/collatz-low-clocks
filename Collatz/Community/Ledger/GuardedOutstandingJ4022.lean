set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4022.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4022, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4022 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4022.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4022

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










/-- Cell 0 at j = 4022: u = 0 + 4022*2 = 8044, B = 4633426, arrivals 154/108. -/
theorem cell0_arrivals :
    iter 154 4633426 = 1 ∧ iter 108 41700833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4633426 ↔ P 41700833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4633426 = iter 153 41700833 := by
  decide +kernel
/-- Cell 1 at j = 4022: u = 1 + 4022*4 = 16089, B = 9267346, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 9267346 = 1 ∧ iter 128 83406113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9267346 ↔ P 83406113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 260939. -/
theorem cell1_meet : iter 21 9267346 = iter 21 83406113 := by
  decide +kernel
/-- Cell 2 at j = 4022: u = 7 + 4022*8 = 32183, B = 18537490, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 18537490 = 1 ∧ iter 129 166837409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18537490 ↔ P 166837409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18537490 ≠ iter k 166837409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4022: u = 11 + 4022*16 = 64363, B = 37073170, arrivals 168/157. -/
theorem cell3_arrivals :
    iter 168 37073170 = 1 ∧ iter 157 333658529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37073170 ↔ P 333658529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37073170 ≠ iter k 333658529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4022: u = 19 + 4022*32 = 128723, B = 74144530, arrivals 169/158. -/
theorem cell4_arrivals :
    iter 169 74144530 = 1 ∧ iter 158 667300769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74144530 ↔ P 667300769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74144530 ≠ iter k 667300769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4022: u = 3 + 4022*64 = 257411, B = 148268818, arrivals 113/151. -/
theorem cell5_arrivals :
    iter 113 148268818 = 1 ∧ iter 151 1334419361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148268818 ↔ P 1334419361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 148268818 = iter 150 1334419361 := by
  decide +kernel
/-- Cell 6 at j = 4022: u = 99 + 4022*128 = 514915, B = 296591122, arrivals 171/198. -/
theorem cell6_arrivals :
    iter 171 296591122 = 1 ∧ iter 198 2669320097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296591122 ↔ P 2669320097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 296591122 ≠ iter k 2669320097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4022: u = 35 + 4022*256 = 1029667, B = 593088274, arrivals 218/172. -/
theorem cell7_arrivals :
    iter 218 593088274 = 1 ∧ iter 172 5337794465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593088274 ↔ P 5337794465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 217, value 2. -/
theorem cell7_meet : iter 217 593088274 = iter 217 5337794465 := by
  decide +kernel
/-- Cell 8 at j = 4022: u = 419 + 4022*512 = 2059683, B = 1186377490, arrivals 143/219. -/
theorem cell8_arrivals :
    iter 143 1186377490 = 1 ∧ iter 219 10677397409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186377490 ↔ P 10677397409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1186377490 = iter 218 10677397409 := by
  decide +kernel
/-- Cell 9 at j = 4022: u = 675 + 4022*1024 = 4119203, B = 2372661010, arrivals 163/174. -/
theorem cell9_arrivals :
    iter 163 2372661010 = 1 ∧ iter 174 21353949089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2372661010 ↔ P 21353949089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2372661010 ≠ iter k 21353949089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4022: u = 163 + 4022*2048 = 8237219, B = 4744638226, arrivals 164/156. -/
theorem cell10_arrivals :
    iter 164 4744638226 = 1 ∧ iter 156 42701744033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4744638226 ↔ P 42701744033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 4744638226 = iter 163 42701744033 := by
  decide +kernel
/-- Cell 11 at j = 4022: u = 1187 + 4022*4096 = 16475299, B = 9489772306, arrivals 149/157. -/
theorem cell11_arrivals :
    iter 149 9489772306 = 1 ∧ iter 157 85407950753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9489772306 ↔ P 85407950753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9489772306 = iter 156 85407950753 := by
  decide +kernel
/-- Cell 12 at j = 4022: u = 7331 + 4022*8192 = 32955555, B = 18982399762, arrivals 147/150. -/
theorem cell12_arrivals :
    iter 147 18982399762 = 1 ∧ iter 150 170841597857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18982399762 ↔ P 170841597857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18982399762 ≠ iter k 170841597857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4022: u = 3235 + 4022*16384 = 65899683, B = 37958217490, arrivals 148/151. -/
theorem cell13_arrivals :
    iter 148 37958217490 = 1 ∧ iter 151 341623957409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37958217490 ↔ P 341623957409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37958217490 ≠ iter k 341623957409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4022: u = 11427 + 4022*32768 = 131804323, B = 75919290130, arrivals 136/255. -/
theorem cell14_arrivals :
    iter 136 75919290130 = 1 ∧ iter 255 683273611169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75919290130 ↔ P 683273611169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75919290130 ≠ iter k 683273611169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4022: u = 27811 + 4022*131072 = 527199395, B = 303666851602, arrivals 170/227. -/
theorem cell16_arrivals :
    iter 170 303666851602 = 1 ∧ iter 227 2733001664417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303666851602 ↔ P 2733001664417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 303666851602 ≠ iter k 2733001664417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4022: u = 224419 + 4022*262144 = 1054567587, B = 607430930194, arrivals 152/171. -/
theorem cell17_arrivals :
    iter 152 607430930194 = 1 ∧ iter 171 5466878371745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607430930194 ↔ P 5466878371745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 607430930194 ≠ iter k 5466878371745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4022: u = 93347 + 4022*524288 = 2108779683, B = 1214657097490, arrivals 126/172. -/
theorem cell18_arrivals :
    iter 126 1214657097490 = 1 ∧ iter 172 10931913877409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214657097490 ↔ P 10931913877409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1214657097490 = iter 171 10931913877409 := by
  decide +kernel
/-- Cell 28 at j = 4022: u = 409824419 + 4022*452984832 = 1822314818723, B = 1049653335584530, arrivals 253/272. -/
theorem cell28_arrivals :
    iter 253 1049653335584530 = 1 ∧ iter 272 9446880020260769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049653335584530 ↔ P 9446880020260769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1049653335584530 ≠ iter k 9446880020260769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4022: [2, 3, 4, 6, 9, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18537490 ≠ iter k 166837409 ∧
    iter k 37073170 ≠ iter k 333658529 ∧
    iter k 74144530 ≠ iter k 667300769 ∧
    iter k 296591122 ≠ iter k 2669320097 ∧
    iter k 2372661010 ≠ iter k 21353949089 ∧
    iter k 18982399762 ≠ iter k 170841597857 ∧
    iter k 37958217490 ≠ iter k 341623957409 ∧
    iter k 75919290130 ≠ iter k 683273611169 ∧
    iter k 303666851602 ≠ iter k 2733001664417 ∧
    iter k 607430930194 ≠ iter k 5466878371745 ∧
    iter k 1049653335584530 ≠ iter k 9446880020260769 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4022
