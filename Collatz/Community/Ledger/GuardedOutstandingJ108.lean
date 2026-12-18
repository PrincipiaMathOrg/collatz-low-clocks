set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 108.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 108, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 108 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 108.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ108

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










/-- Cell 0 at j = 108: u = 0 + 108*2 = 216, B = 124498, arrivals 44/79. -/
theorem cell0_arrivals :
    iter 44 124498 = 1 ∧ iter 79 1120481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124498 ↔ P 1120481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 124498 ≠ iter k 1120481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 108: u = 1 + 108*4 = 433, B = 249490, arrivals 61/80. -/
theorem cell1_arrivals :
    iter 61 249490 = 1 ∧ iter 80 2245409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249490 ↔ P 2245409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 249490 ≠ iter k 2245409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 108: u = 7 + 108*8 = 871, B = 501778, arrivals 89/62. -/
theorem cell2_arrivals :
    iter 89 501778 = 1 ∧ iter 62 4516001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501778 ↔ P 4516001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 501778 ≠ iter k 4516001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 108: u = 11 + 108*16 = 1739, B = 1001746, arrivals 77/77. -/
theorem cell3_arrivals :
    iter 77 1001746 = 1 ∧ iter 77 9015713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001746 ↔ P 9015713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 8588. -/
theorem cell3_meet : iter 56 1001746 = iter 56 9015713 := by
  decide +kernel
/-- Cell 4 at j = 108: u = 19 + 108*32 = 3475, B = 2001682, arrivals 67/167. -/
theorem cell4_arrivals :
    iter 67 2001682 = 1 ∧ iter 167 18015137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2001682 ↔ P 18015137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 2001682 = iter 166 18015137 := by
  decide +kernel
/-- Cell 5 at j = 108: u = 3 + 108*64 = 6915, B = 3983122, arrivals 187/65. -/
theorem cell5_arrivals :
    iter 187 3983122 = 1 ∧ iter 65 35848097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3983122 ↔ P 35848097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 3983122 = iter 186 35848097 := by
  decide +kernel
/-- Cell 6 at j = 108: u = 99 + 108*128 = 13923, B = 8019730, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 8019730 = 1 ∧ iter 169 72177569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8019730 ↔ P 72177569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2286326. -/
theorem cell6_meet : iter 24 8019730 = iter 24 72177569 := by
  decide +kernel
/-- Cell 7 at j = 108: u = 35 + 108*256 = 27683, B = 15945490, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 15945490 = 1 ∧ iter 113 143509409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15945490 ↔ P 143509409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1596350. -/
theorem cell7_meet : iter 16 15945490 = iter 16 143509409 := by
  decide +kernel
/-- Cell 8 at j = 108: u = 419 + 108*512 = 55715, B = 32091922, arrivals 82/114. -/
theorem cell8_arrivals :
    iter 82 32091922 = 1 ∧ iter 114 288827297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32091922 ↔ P 288827297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 32091922 = iter 113 288827297 := by
  decide +kernel
/-- Cell 9 at j = 108: u = 675 + 108*1024 = 111267, B = 64089874, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 64089874 = 1 ∧ iter 134 576808865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64089874 ↔ P 576808865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 6527. -/
theorem cell9_meet : iter 83 64089874 = iter 83 576808865 := by
  decide +kernel
/-- Cell 10 at j = 108: u = 163 + 108*2048 = 221347, B = 127495954, arrivals 89/89. -/
theorem cell10_arrivals :
    iter 89 127495954 = 1 ∧ iter 89 1147463585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127495954 ↔ P 1147463585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 64, value 1424. -/
theorem cell10_meet : iter 64 127495954 = iter 64 1147463585 := by
  decide +kernel
/-- Cell 11 at j = 108: u = 1187 + 108*4096 = 443555, B = 255487762, arrivals 128/117. -/
theorem cell11_arrivals :
    iter 128 255487762 = 1 ∧ iter 117 2299389857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255487762 ↔ P 2299389857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 255487762 ≠ iter k 2299389857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 108: u = 7331 + 108*8192 = 892067, B = 513830674, arrivals 194/148. -/
theorem cell12_arrivals :
    iter 194 513830674 = 1 ∧ iter 148 4624476065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513830674 ↔ P 4624476065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 513830674 = iter 193 4624476065 := by
  decide +kernel
/-- Cell 13 at j = 108: u = 3235 + 108*16384 = 1772707, B = 1021079314, arrivals 87/214. -/
theorem cell13_arrivals :
    iter 87 1021079314 = 1 ∧ iter 214 9189713825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021079314 ↔ P 9189713825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1021079314 ≠ iter k 9189713825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 108: u = 11427 + 108*32768 = 3550371, B = 2045013778, arrivals 123/120. -/
theorem cell14_arrivals :
    iter 123 2045013778 = 1 ∧ iter 120 18405124001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2045013778 ↔ P 18405124001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2045013778 ≠ iter k 18405124001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 108: u = 27811 + 108*131072 = 14183587, B = 8169746194, arrivals 106/217. -/
theorem cell16_arrivals :
    iter 106 8169746194 = 1 ∧ iter 217 73527715745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8169746194 ↔ P 73527715745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 8169746194 ≠ iter k 73527715745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 108: u = 224419 + 108*262144 = 28535971, B = 16436719378, arrivals 91/218. -/
theorem cell17_arrivals :
    iter 91 16436719378 = 1 ∧ iter 218 147930474401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16436719378 ↔ P 147930474401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 16436719378 ≠ iter k 147930474401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 108: u = 93347 + 108*524288 = 56716451, B = 32668675858, arrivals 176/162. -/
theorem cell18_arrivals :
    iter 176 32668675858 = 1 ∧ iter 162 294018082721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32668675858 ↔ P 294018082721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 32668675858 = iter 175 294018082721 := by
  decide +kernel
/-- Cell 28 at j = 108: u = 409824419 + 108*452984832 = 49332186275, B = 28415339294482, arrivals 194/197. -/
theorem cell28_arrivals :
    iter 194 28415339294482 = 1 ∧ iter 197 255738053650337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28415339294482 ↔ P 255738053650337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 28415339294482 ≠ iter k 255738053650337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 108: [0, 1, 2, 11, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 124498 ≠ iter k 1120481 ∧
    iter k 249490 ≠ iter k 2245409 ∧
    iter k 501778 ≠ iter k 4516001 ∧
    iter k 255487762 ≠ iter k 2299389857 ∧
    iter k 1021079314 ≠ iter k 9189713825 ∧
    iter k 2045013778 ≠ iter k 18405124001 ∧
    iter k 8169746194 ≠ iter k 73527715745 ∧
    iter k 16436719378 ≠ iter k 147930474401 ∧
    iter k 28415339294482 ≠ iter k 255738053650337 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ108
