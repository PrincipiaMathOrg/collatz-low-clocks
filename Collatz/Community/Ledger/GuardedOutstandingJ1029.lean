set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1029.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1029, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1029 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1029.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1029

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










/-- Cell 0 at j = 1029: u = 0 + 1029*2 = 2058, B = 1185490, arrivals 68/98. -/
theorem cell0_arrivals :
    iter 68 1185490 = 1 ∧ iter 98 10669409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185490 ↔ P 10669409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 1185490 = iter 97 10669409 := by
  decide +kernel
/-- Cell 1 at j = 1029: u = 1 + 1029*4 = 4117, B = 2371474, arrivals 69/99. -/
theorem cell1_arrivals :
    iter 69 2371474 = 1 ∧ iter 99 21343265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2371474 ↔ P 21343265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 2371474 = iter 98 21343265 := by
  decide +kernel
/-- Cell 2 at j = 1029: u = 7 + 1029*8 = 8239, B = 4745746, arrivals 84/100. -/
theorem cell2_arrivals :
    iter 84 4745746 = 1 ∧ iter 100 42711713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4745746 ↔ P 42711713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 4745746 = iter 99 42711713 := by
  decide +kernel
/-- Cell 3 at j = 1029: u = 11 + 1029*16 = 16475, B = 9489682, arrivals 101/117. -/
theorem cell3_arrivals :
    iter 101 9489682 = 1 ∧ iter 117 85407137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9489682 ↔ P 85407137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 9489682 = iter 116 85407137 := by
  decide +kernel
/-- Cell 4 at j = 1029: u = 19 + 1029*32 = 32947, B = 18977554, arrivals 118/75. -/
theorem cell4_arrivals :
    iter 118 18977554 = 1 ∧ iter 75 170797985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18977554 ↔ P 170797985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18977554 ≠ iter k 170797985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1029: u = 3 + 1029*64 = 65859, B = 37934866, arrivals 260/92. -/
theorem cell5_arrivals :
    iter 260 37934866 = 1 ∧ iter 92 341413793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37934866 ↔ P 341413793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 259, value 2. -/
theorem cell5_meet : iter 259 37934866 = iter 259 341413793 := by
  decide +kernel
/-- Cell 6 at j = 1029: u = 99 + 1029*128 = 131811, B = 75923218, arrivals 120/215. -/
theorem cell6_arrivals :
    iter 120 75923218 = 1 ∧ iter 215 683308961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75923218 ↔ P 683308961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 75923218 ≠ iter k 683308961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1029: u = 35 + 1029*256 = 263459, B = 151752466, arrivals 189/94. -/
theorem cell7_arrivals :
    iter 189 151752466 = 1 ∧ iter 94 1365772193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151752466 ↔ P 1365772193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 151752466 ≠ iter k 1365772193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1029: u = 419 + 1029*512 = 527267, B = 303705874, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 303705874 = 1 ∧ iter 106 2733352865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303705874 ↔ P 2733352865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 1141472. -/
theorem cell8_meet : iter 35 303705874 = iter 35 2733352865 := by
  decide +kernel
/-- Cell 9 at j = 1029: u = 675 + 1029*1024 = 1054371, B = 607317778, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 607317778 = 1 ∧ iter 91 5465860001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607317778 ↔ P 5465860001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 64271. -/
theorem cell9_meet : iter 56 607317778 = iter 56 5465860001 := by
  decide +kernel
/-- Cell 10 at j = 1029: u = 163 + 1029*2048 = 2107555, B = 1213951762, arrivals 181/127. -/
theorem cell10_arrivals :
    iter 181 1213951762 = 1 ∧ iter 127 10925565857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213951762 ↔ P 10925565857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1213951762 = iter 180 10925565857 := by
  decide +kernel
/-- Cell 11 at j = 1029: u = 1187 + 1029*4096 = 4215971, B = 2428399378, arrivals 182/98. -/
theorem cell11_arrivals :
    iter 182 2428399378 = 1 ∧ iter 98 21855594401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2428399378 ↔ P 21855594401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 2428399378 = iter 181 21855594401 := by
  decide +kernel
/-- Cell 12 at j = 1029: u = 7331 + 1029*8192 = 8436899, B = 4859653906, arrivals 94/221. -/
theorem cell12_arrivals :
    iter 94 4859653906 = 1 ∧ iter 221 43736885153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4859653906 ↔ P 43736885153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4859653906 ≠ iter k 43736885153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1029: u = 3235 + 1029*16384 = 16862371, B = 9712725778, arrivals 222/149. -/
theorem cell13_arrivals :
    iter 222 9712725778 = 1 ∧ iter 149 87414532001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9712725778 ↔ P 87414532001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9712725778 ≠ iter k 87414532001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1029: u = 11427 + 1029*32768 = 33729699, B = 19428306706, arrivals 112/120. -/
theorem cell14_arrivals :
    iter 112 19428306706 = 1 ∧ iter 120 174854760353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19428306706 ↔ P 174854760353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 2. -/
theorem cell14_meet : iter 119 19428306706 = iter 119 174854760353 := by
  decide +kernel
/-- Cell 16 at j = 1029: u = 27811 + 1029*131072 = 134900899, B = 77702917906, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 77702917906 = 1 ∧ iter 225 699326261153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77702917906 ↔ P 699326261153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 187967. -/
theorem cell16_meet : iter 109 77702917906 = iter 109 699326261153 := by
  decide +kernel
/-- Cell 17 at j = 1029: u = 224419 + 1029*262144 = 269970595, B = 155503062802, arrivals 226/169. -/
theorem cell17_arrivals :
    iter 226 155503062802 = 1 ∧ iter 169 1399527565217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155503062802 ↔ P 1399527565217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 155503062802 ≠ iter k 1399527565217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1029: u = 93347 + 1029*524288 = 539585699, B = 310801362706, arrivals 227/284. -/
theorem cell18_arrivals :
    iter 227 310801362706 = 1 ∧ iter 284 2797212264353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310801362706 ↔ P 2797212264353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 310801362706 ≠ iter k 2797212264353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1029: u = 409824419 + 1029*452984832 = 466531216547, B = 268721980731154, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 268721980731154 = 1 ∧ iter 259 2418497826580385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268721980731154 ↔ P 2418497826580385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 79891345649. -/
theorem cell28_meet : iter 45 268721980731154 = iter 45 2418497826580385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1029: [4, 6, 7, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18977554 ≠ iter k 170797985 ∧
    iter k 75923218 ≠ iter k 683308961 ∧
    iter k 151752466 ≠ iter k 1365772193 ∧
    iter k 4859653906 ≠ iter k 43736885153 ∧
    iter k 9712725778 ≠ iter k 87414532001 ∧
    iter k 155503062802 ≠ iter k 1399527565217 ∧
    iter k 310801362706 ≠ iter k 2797212264353 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1029
