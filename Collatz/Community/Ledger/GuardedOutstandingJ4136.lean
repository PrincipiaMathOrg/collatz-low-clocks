set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4136.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4136, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4136 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4136.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4136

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










/-- Cell 0 at j = 4136: u = 0 + 4136*2 = 8272, B = 4764754, arrivals 116/116. -/
theorem cell0_arrivals :
    iter 116 4764754 = 1 ∧ iter 116 42882785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4764754 ↔ P 42882785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 692. -/
theorem cell0_meet : iter 92 4764754 = iter 92 42882785 := by
  decide +kernel
/-- Cell 1 at j = 4136: u = 1 + 4136*4 = 16545, B = 9530002, arrivals 55/55. -/
theorem cell1_arrivals :
    iter 55 9530002 = 1 ∧ iter 55 85770017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9530002 ↔ P 85770017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 201251. -/
theorem cell1_meet : iter 23 9530002 = iter 23 85770017 := by
  decide +kernel
/-- Cell 2 at j = 4136: u = 7 + 4136*8 = 33095, B = 19062802, arrivals 129/118. -/
theorem cell2_arrivals :
    iter 129 19062802 = 1 ∧ iter 118 171565217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19062802 ↔ P 171565217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19062802 ≠ iter k 171565217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4136: u = 11 + 4136*16 = 66187, B = 38123794, arrivals 119/176. -/
theorem cell3_arrivals :
    iter 119 38123794 = 1 ∧ iter 176 343114145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38123794 ↔ P 343114145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38123794 ≠ iter k 343114145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4136: u = 19 + 4136*32 = 132371, B = 76245778, arrivals 120/177. -/
theorem cell4_arrivals :
    iter 120 76245778 = 1 ∧ iter 177 686212001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76245778 ↔ P 686212001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76245778 ≠ iter k 686212001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4136: u = 3 + 4136*64 = 264707, B = 152471314, arrivals 159/105. -/
theorem cell5_arrivals :
    iter 159 152471314 = 1 ∧ iter 105 1372241825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152471314 ↔ P 1372241825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 152471314 = iter 158 1372241825 := by
  decide +kernel
/-- Cell 6 at j = 4136: u = 99 + 4136*128 = 529507, B = 304996114, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 304996114 = 1 ∧ iter 160 2744965025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304996114 ↔ P 2744965025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 1528427. -/
theorem cell6_meet : iter 33 304996114 = iter 33 2744965025 := by
  decide +kernel
/-- Cell 7 at j = 4136: u = 35 + 4136*256 = 1058851, B = 609898258, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 609898258 = 1 ∧ iter 107 5489084321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609898258 ↔ P 5489084321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61058693. -/
theorem cell7_meet : iter 16 609898258 = iter 16 5489084321 := by
  decide +kernel
/-- Cell 8 at j = 4136: u = 419 + 4136*512 = 2118051, B = 1219997458, arrivals 238/238. -/
theorem cell8_arrivals :
    iter 238 1219997458 = 1 ∧ iter 238 10979977121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219997458 ↔ P 10979977121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 91603127. -/
theorem cell8_meet : iter 18 1219997458 = iter 18 10979977121 := by
  decide +kernel
/-- Cell 9 at j = 4136: u = 675 + 4136*1024 = 4235939, B = 2439900946, arrivals 144/125. -/
theorem cell9_arrivals :
    iter 144 2439900946 = 1 ∧ iter 125 21959108513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2439900946 ↔ P 21959108513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2439900946 ≠ iter k 21959108513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4136: u = 163 + 4136*2048 = 8470691, B = 4879118098, arrivals 107/240. -/
theorem cell10_arrivals :
    iter 107 4879118098 = 1 ∧ iter 240 43912062881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4879118098 ↔ P 43912062881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4879118098 ≠ iter k 43912062881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4136: u = 1187 + 4136*4096 = 16942243, B = 9758732050, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 9758732050 = 1 ∧ iter 111 87828588449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9758732050 ↔ P 87828588449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 1631972. -/
theorem cell11_meet : iter 49 9758732050 = iter 49 87828588449 := by
  decide +kernel
/-- Cell 12 at j = 4136: u = 7331 + 4136*8192 = 33889443, B = 19520319250, arrivals 139/242. -/
theorem cell12_arrivals :
    iter 139 19520319250 = 1 ∧ iter 242 175682873249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19520319250 ↔ P 175682873249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19520319250 ≠ iter k 175682873249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4136: u = 3235 + 4136*16384 = 67767459, B = 39034056466, arrivals 167/205. -/
theorem cell13_arrivals :
    iter 167 39034056466 = 1 ∧ iter 205 351306508193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39034056466 ↔ P 351306508193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 39034056466 = iter 204 351306508193 := by
  decide +kernel
/-- Cell 14 at j = 4136: u = 11427 + 4136*32768 = 135539875, B = 78070968082, arrivals 179/168. -/
theorem cell14_arrivals :
    iter 179 78070968082 = 1 ∧ iter 168 702638712737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78070968082 ↔ P 702638712737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78070968082 ≠ iter k 702638712737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4136: u = 27811 + 4136*131072 = 542141603, B = 312273563410, arrivals 170/135. -/
theorem cell16_arrivals :
    iter 170 312273563410 = 1 ∧ iter 135 2810462070689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312273563410 ↔ P 2810462070689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 312273563410 ≠ iter k 2810462070689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4136: u = 224419 + 4136*262144 = 1084452003, B = 624644353810, arrivals 190/228. -/
theorem cell17_arrivals :
    iter 190 624644353810 = 1 ∧ iter 228 5621799184289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624644353810 ↔ P 5621799184289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 624644353810 = iter 227 5621799184289 := by
  decide +kernel
/-- Cell 18 at j = 4136: u = 93347 + 4136*524288 = 2168548515, B = 1249083944722, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 1249083944722 = 1 ∧ iter 172 11241755502497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249083944722 ↔ P 11241755502497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 947. -/
theorem cell18_meet : iter 146 1249083944722 = iter 146 11241755502497 := by
  decide +kernel
/-- Cell 28 at j = 4136: u = 409824419 + 4136*452984832 = 1873955089571, B = 1079398131592978, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1079398131592978 = 1 ∧ iter 253 9714583184336801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079398131592978 ↔ P 9714583184336801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 507111146930. -/
theorem cell28_meet : iter 38 1079398131592978 = iter 38 9714583184336801 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4136: [2, 3, 4, 9, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19062802 ≠ iter k 171565217 ∧
    iter k 38123794 ≠ iter k 343114145 ∧
    iter k 76245778 ≠ iter k 686212001 ∧
    iter k 2439900946 ≠ iter k 21959108513 ∧
    iter k 4879118098 ≠ iter k 43912062881 ∧
    iter k 19520319250 ≠ iter k 175682873249 ∧
    iter k 78070968082 ≠ iter k 702638712737 ∧
    iter k 312273563410 ≠ iter k 2810462070689 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4136
