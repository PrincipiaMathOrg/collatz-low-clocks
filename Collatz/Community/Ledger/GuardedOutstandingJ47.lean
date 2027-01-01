set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 47.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 47, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 47 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 47.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ47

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










/-- Cell 0 at j = 47: u = 0 + 47*2 = 94, B = 54226, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 54226 = 1 ∧ iter 119 488033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54226 ↔ P 488033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 3098. -/
theorem cell0_meet : iter 39 54226 = iter 39 488033 := by
  decide +kernel
/-- Cell 1 at j = 47: u = 1 + 47*4 = 189, B = 108946, arrivals 36/101. -/
theorem cell1_arrivals :
    iter 36 108946 = 1 ∧ iter 101 980513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108946 ↔ P 980513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 108946 ≠ iter k 980513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 47: u = 7 + 47*8 = 383, B = 220690, arrivals 121/86. -/
theorem cell2_arrivals :
    iter 121 220690 = 1 ∧ iter 86 1986209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220690 ↔ P 1986209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 220690 ≠ iter k 1986209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 47: u = 11 + 47*16 = 763, B = 439570, arrivals 49/65. -/
theorem cell3_arrivals :
    iter 49 439570 = 1 ∧ iter 65 3956129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439570 ↔ P 3956129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 2. -/
theorem cell3_meet : iter 64 439570 = iter 64 3956129 := by
  decide +kernel
/-- Cell 4 at j = 47: u = 19 + 47*32 = 1523, B = 877330, arrivals 85/115. -/
theorem cell4_arrivals :
    iter 85 877330 = 1 ∧ iter 115 7895969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877330 ↔ P 7895969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 877330 = iter 114 7895969 := by
  decide +kernel
/-- Cell 5 at j = 47: u = 3 + 47*64 = 3011, B = 1734418, arrivals 135/70. -/
theorem cell5_arrivals :
    iter 135 1734418 = 1 ∧ iter 70 15609761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1734418 ↔ P 15609761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1734418 ≠ iter k 15609761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 47: u = 99 + 47*128 = 6115, B = 3522322, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 3522322 = 1 ∧ iter 133 31700897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3522322 ↔ P 31700897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 111575. -/
theorem cell6_meet : iter 24 3522322 = iter 24 31700897 := by
  decide +kernel
/-- Cell 7 at j = 47: u = 35 + 47*256 = 12067, B = 6950674, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 6950674 = 1 ∧ iter 134 62556065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6950674 ↔ P 62556065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 1565669. -/
theorem cell7_meet : iter 18 6950674 = iter 18 62556065 := by
  decide +kernel
/-- Cell 8 at j = 47: u = 419 + 47*512 = 24483, B = 14102290, arrivals 89/100. -/
theorem cell8_arrivals :
    iter 89 14102290 = 1 ∧ iter 100 126920609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14102290 ↔ P 126920609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 14102290 ≠ iter k 126920609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 47: u = 675 + 47*1024 = 48803, B = 28110610, arrivals 71/285. -/
theorem cell9_arrivals :
    iter 71 28110610 = 1 ∧ iter 285 252995489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28110610 ↔ P 252995489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 284, value 2. -/
theorem cell9_meet : iter 284 28110610 = iter 284 252995489 := by
  decide +kernel
/-- Cell 10 at j = 47: u = 163 + 47*2048 = 96419, B = 55537426, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 55537426 = 1 ∧ iter 167 499836833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55537426 ↔ P 499836833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 9785. -/
theorem cell10_meet : iter 41 55537426 = iter 41 499836833 := by
  decide +kernel
/-- Cell 11 at j = 47: u = 1187 + 47*4096 = 193699, B = 111570706, arrivals 130/176. -/
theorem cell11_arrivals :
    iter 130 111570706 = 1 ∧ iter 176 1004136353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111570706 ↔ P 1004136353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 111570706 = iter 175 1004136353 := by
  decide +kernel
/-- Cell 12 at j = 47: u = 7331 + 47*8192 = 392355, B = 225996562, arrivals 169/93. -/
theorem cell12_arrivals :
    iter 169 225996562 = 1 ∧ iter 93 2033969057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225996562 ↔ P 2033969057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 225996562 = iter 168 2033969057 := by
  decide +kernel
/-- Cell 13 at j = 47: u = 3235 + 47*16384 = 773283, B = 445411090, arrivals 151/113. -/
theorem cell13_arrivals :
    iter 151 445411090 = 1 ∧ iter 113 4008699809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445411090 ↔ P 4008699809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 445411090 = iter 150 4008699809 := by
  decide +kernel
/-- Cell 14 at j = 47: u = 11427 + 47*32768 = 1551523, B = 893677330, arrivals 152/217. -/
theorem cell14_arrivals :
    iter 152 893677330 = 1 ∧ iter 217 8043095969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893677330 ↔ P 8043095969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 893677330 ≠ iter k 8043095969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 47: u = 27811 + 47*131072 = 6188195, B = 3564400402, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 3564400402 = 1 ∧ iter 143 32079603617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3564400402 ↔ P 32079603617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 2232785. -/
theorem cell16_meet : iter 36 3564400402 = iter 36 32079603617 := by
  decide +kernel
/-- Cell 17 at j = 47: u = 224419 + 47*262144 = 12545187, B = 7226027794, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 7226027794 = 1 ∧ iter 155 65034250145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7226027794 ↔ P 65034250145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 1208423. -/
theorem cell17_meet : iter 49 7226027794 = iter 49 65034250145 := by
  decide +kernel
/-- Cell 18 at j = 47: u = 93347 + 47*524288 = 24734883, B = 14247292690, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 14247292690 = 1 ∧ iter 148 128225634209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14247292690 ↔ P 128225634209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 893477. -/
theorem cell18_meet : iter 52 14247292690 = iter 52 128225634209 := by
  decide +kernel
/-- Cell 28 at j = 47: u = 409824419 + 47*452984832 = 21700111523, B = 12499264237330, arrivals 188/207. -/
theorem cell28_arrivals :
    iter 188 12499264237330 = 1 ∧ iter 207 112493378135969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12499264237330 ↔ P 112493378135969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 12499264237330 ≠ iter k 112493378135969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 47: [1, 2, 5, 8, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 108946 ≠ iter k 980513 ∧
    iter k 220690 ≠ iter k 1986209 ∧
    iter k 1734418 ≠ iter k 15609761 ∧
    iter k 14102290 ≠ iter k 126920609 ∧
    iter k 893677330 ≠ iter k 8043095969 ∧
    iter k 12499264237330 ≠ iter k 112493378135969 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ47
