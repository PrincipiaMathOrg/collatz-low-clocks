set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 829.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 829, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 829 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 829.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ829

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










/-- Cell 0 at j = 829: u = 0 + 829*2 = 1658, B = 955090, arrivals 158/85. -/
theorem cell0_arrivals :
    iter 158 955090 = 1 ∧ iter 85 8595809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955090 ↔ P 8595809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 955090 ≠ iter k 8595809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 829: u = 1 + 829*4 = 3317, B = 1910674, arrivals 56/159. -/
theorem cell1_arrivals :
    iter 56 1910674 = 1 ∧ iter 159 17196065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1910674 ↔ P 17196065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1910674 ≠ iter k 17196065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 829: u = 7 + 829*8 = 6639, B = 3824146, arrivals 133/95. -/
theorem cell2_arrivals :
    iter 133 3824146 = 1 ∧ iter 95 34417313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3824146 ↔ P 34417313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3824146 = iter 132 34417313 := by
  decide +kernel
/-- Cell 3 at j = 829: u = 11 + 829*16 = 13275, B = 7646482, arrivals 115/134. -/
theorem cell3_arrivals :
    iter 115 7646482 = 1 ∧ iter 134 68818337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7646482 ↔ P 68818337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7646482 ≠ iter k 68818337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 829: u = 19 + 829*32 = 26547, B = 15291154, arrivals 116/62. -/
theorem cell4_arrivals :
    iter 116 15291154 = 1 ∧ iter 62 137620385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15291154 ↔ P 137620385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 15291154 = iter 115 137620385 := by
  decide +kernel
/-- Cell 5 at j = 829: u = 3 + 829*64 = 53059, B = 30562066, arrivals 228/90. -/
theorem cell5_arrivals :
    iter 228 30562066 = 1 ∧ iter 90 275058593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30562066 ↔ P 275058593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 227, value 2. -/
theorem cell5_meet : iter 227 30562066 = iter 227 275058593 := by
  decide +kernel
/-- Cell 6 at j = 829: u = 99 + 829*128 = 106211, B = 61177618, arrivals 88/99. -/
theorem cell6_arrivals :
    iter 88 61177618 = 1 ∧ iter 99 550598561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61177618 ↔ P 550598561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 61177618 ≠ iter k 550598561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 829: u = 35 + 829*256 = 212259, B = 122261266, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 122261266 = 1 ∧ iter 89 1100351393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122261266 ↔ P 1100351393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 3872792. -/
theorem cell7_meet : iter 24 122261266 = iter 24 1100351393 := by
  decide +kernel
/-- Cell 8 at j = 829: u = 419 + 829*512 = 424867, B = 244723474, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 244723474 = 1 ∧ iter 93 2202511265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244723474 ↔ P 2202511265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 1552142. -/
theorem cell8_meet : iter 39 244723474 = iter 39 2202511265 := by
  decide +kernel
/-- Cell 9 at j = 829: u = 675 + 829*1024 = 849571, B = 489352978, arrivals 205/140. -/
theorem cell9_arrivals :
    iter 205 489352978 = 1 ∧ iter 140 4404176801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489352978 ↔ P 4404176801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 489352978 ≠ iter k 4404176801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 829: u = 163 + 829*2048 = 1697955, B = 978022162, arrivals 111/149. -/
theorem cell10_arrivals :
    iter 111 978022162 = 1 ∧ iter 149 8802199457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978022162 ↔ P 8802199457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 978022162 = iter 148 8802199457 := by
  decide +kernel
/-- Cell 11 at j = 829: u = 1187 + 829*4096 = 3396771, B = 1956540178, arrivals 104/188. -/
theorem cell11_arrivals :
    iter 104 1956540178 = 1 ∧ iter 188 17608861601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1956540178 ↔ P 17608861601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 1956540178 = iter 187 17608861601 := by
  decide +kernel
/-- Cell 12 at j = 829: u = 7331 + 829*8192 = 6798499, B = 3915935506, arrivals 143/151. -/
theorem cell12_arrivals :
    iter 143 3915935506 = 1 ∧ iter 151 35243419553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3915935506 ↔ P 35243419553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 3915935506 = iter 150 35243419553 := by
  decide +kernel
/-- Cell 13 at j = 829: u = 3235 + 829*16384 = 13585571, B = 7825288978, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 7825288978 = 1 ∧ iter 152 70427600801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7825288978 ↔ P 70427600801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 101. -/
theorem cell13_meet : iter 134 7825288978 = iter 134 70427600801 := by
  decide +kernel
/-- Cell 14 at j = 829: u = 11427 + 829*32768 = 27176099, B = 15653433106, arrivals 191/180. -/
theorem cell14_arrivals :
    iter 191 15653433106 = 1 ∧ iter 180 140880897953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15653433106 ↔ P 140880897953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15653433106 ≠ iter k 140880897953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 829: u = 27811 + 829*131072 = 108686499, B = 62603423506, arrivals 239/193. -/
theorem cell16_arrivals :
    iter 239 62603423506 = 1 ∧ iter 193 563430811553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62603423506 ↔ P 563430811553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 62603423506 = iter 238 563430811553 := by
  decide +kernel
/-- Cell 17 at j = 829: u = 224419 + 829*262144 = 217541795, B = 125304074002, arrivals 148/213. -/
theorem cell17_arrivals :
    iter 148 125304074002 = 1 ∧ iter 213 1127736666017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125304074002 ↔ P 1127736666017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 125304074002 ≠ iter k 1127736666017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 829: u = 93347 + 829*524288 = 434728099, B = 250403385106, arrivals 157/214. -/
theorem cell18_arrivals :
    iter 157 250403385106 = 1 ∧ iter 214 2253630465953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250403385106 ↔ P 2253630465953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 250403385106 ≠ iter k 2253630465953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 829: u = 409824419 + 829*452984832 = 375934250147, B = 216538128084754, arrivals 127/127. -/
theorem cell28_arrivals :
    iter 127 216538128084754 = 1 ∧ iter 127 1948843152762785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216538128084754 ↔ P 1948843152762785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 44756750. -/
theorem cell28_meet : iter 65 216538128084754 = iter 65 1948843152762785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 829: [0, 1, 3, 6, 9, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 955090 ≠ iter k 8595809 ∧
    iter k 1910674 ≠ iter k 17196065 ∧
    iter k 7646482 ≠ iter k 68818337 ∧
    iter k 61177618 ≠ iter k 550598561 ∧
    iter k 489352978 ≠ iter k 4404176801 ∧
    iter k 15653433106 ≠ iter k 140880897953 ∧
    iter k 125304074002 ≠ iter k 1127736666017 ∧
    iter k 250403385106 ≠ iter k 2253630465953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ829
