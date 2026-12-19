set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 368.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 368, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 368 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 368.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ368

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










/-- Cell 0 at j = 368: u = 0 + 368*2 = 736, B = 424018, arrivals 41/114. -/
theorem cell0_arrivals :
    iter 41 424018 = 1 ∧ iter 114 3816161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424018 ↔ P 3816161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 424018 ≠ iter k 3816161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 368: u = 1 + 368*4 = 1473, B = 848530, arrivals 180/115. -/
theorem cell1_arrivals :
    iter 180 848530 = 1 ∧ iter 115 7636769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848530 ↔ P 7636769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 848530 ≠ iter k 7636769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 368: u = 7 + 368*8 = 2951, B = 1699858, arrivals 135/124. -/
theorem cell2_arrivals :
    iter 135 1699858 = 1 ∧ iter 124 15298721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1699858 ↔ P 15298721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1699858 ≠ iter k 15298721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 368: u = 11 + 368*16 = 5899, B = 3397906, arrivals 125/144. -/
theorem cell3_arrivals :
    iter 125 3397906 = 1 ∧ iter 144 30581153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3397906 ↔ P 30581153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3397906 ≠ iter k 30581153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 368: u = 19 + 368*32 = 11795, B = 6794002, arrivals 118/91. -/
theorem cell4_arrivals :
    iter 118 6794002 = 1 ∧ iter 91 61146017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6794002 ↔ P 61146017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6794002 ≠ iter k 61146017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 368: u = 3 + 368*64 = 23555, B = 13567762, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 13567762 = 1 ∧ iter 92 122109857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13567762 ↔ P 122109857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 1719110. -/
theorem cell5_meet : iter 22 13567762 = iter 22 122109857 := by
  decide +kernel
/-- Cell 6 at j = 368: u = 99 + 368*128 = 47203, B = 27189010, arrivals 166/90. -/
theorem cell6_arrivals :
    iter 166 27189010 = 1 ∧ iter 90 244701089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27189010 ↔ P 244701089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 27189010 = iter 165 244701089 := by
  decide +kernel
/-- Cell 7 at j = 368: u = 35 + 368*256 = 94243, B = 54284050, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 54284050 = 1 ∧ iter 110 488556449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54284050 ↔ P 488556449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5434535. -/
theorem cell7_meet : iter 16 54284050 = iter 16 488556449 := by
  decide +kernel
/-- Cell 8 at j = 368: u = 419 + 368*512 = 188835, B = 108769042, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 108769042 = 1 ∧ iter 103 978921377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108769042 ↔ P 978921377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 8166890. -/
theorem cell8_meet : iter 18 108769042 = iter 18 978921377 := by
  decide +kernel
/-- Cell 9 at j = 368: u = 675 + 368*1024 = 377507, B = 217444114, arrivals 123/177. -/
theorem cell9_arrivals :
    iter 123 217444114 = 1 ∧ iter 177 1956997025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217444114 ↔ P 1956997025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 217444114 = iter 176 1956997025 := by
  decide +kernel
/-- Cell 10 at j = 368: u = 163 + 368*2048 = 753827, B = 434204434, arrivals 113/189. -/
theorem cell10_arrivals :
    iter 113 434204434 = 1 ∧ iter 189 3907839905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434204434 ↔ P 3907839905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 434204434 = iter 188 3907839905 := by
  decide +kernel
/-- Cell 11 at j = 368: u = 1187 + 368*4096 = 1508515, B = 868904722, arrivals 190/171. -/
theorem cell11_arrivals :
    iter 190 868904722 = 1 ∧ iter 171 7820142497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868904722 ↔ P 7820142497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 868904722 ≠ iter k 7820142497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 368: u = 7331 + 368*8192 = 3021987, B = 1740664594, arrivals 126/218. -/
theorem cell12_arrivals :
    iter 126 1740664594 = 1 ∧ iter 218 15665981345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1740664594 ↔ P 15665981345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 1740664594 = iter 217 15665981345 := by
  decide +kernel
/-- Cell 13 at j = 368: u = 3235 + 368*16384 = 6032547, B = 3474747154, arrivals 173/154. -/
theorem cell13_arrivals :
    iter 173 3474747154 = 1 ∧ iter 154 31272724385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3474747154 ↔ P 31272724385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3474747154 ≠ iter k 31272724385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 368: u = 11427 + 368*32768 = 12070051, B = 6952349458, arrivals 98/174. -/
theorem cell14_arrivals :
    iter 98 6952349458 = 1 ∧ iter 174 62571145121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6952349458 ↔ P 62571145121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 6952349458 = iter 173 62571145121 := by
  decide +kernel
/-- Cell 16 at j = 368: u = 27811 + 368*131072 = 48262307, B = 27799088914, arrivals 157/122. -/
theorem cell16_arrivals :
    iter 157 27799088914 = 1 ∧ iter 122 250191800225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27799088914 ↔ P 250191800225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 27799088914 ≠ iter k 250191800225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 368: u = 224419 + 368*262144 = 96693411, B = 55695404818, arrivals 158/112. -/
theorem cell17_arrivals :
    iter 158 55695404818 = 1 ∧ iter 112 501258643361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55695404818 ↔ P 501258643361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 55695404818 = iter 157 501258643361 := by
  decide +kernel
/-- Cell 18 at j = 368: u = 93347 + 368*524288 = 193031331, B = 111186046738, arrivals 178/216. -/
theorem cell18_arrivals :
    iter 178 111186046738 = 1 ∧ iter 216 1000674420641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111186046738 ↔ P 1000674420641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 111186046738 = iter 215 1000674420641 := by
  decide +kernel
/-- Cell 28 at j = 368: u = 409824419 + 368*452984832 = 167108242595, B = 96254347734802, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 96254347734802 = 1 ∧ iter 248 866289129613217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96254347734802 ↔ P 866289129613217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 8048397746. -/
theorem cell28_meet : iter 50 96254347734802 = iter 50 866289129613217 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 368: [0, 1, 2, 3, 4, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 424018 ≠ iter k 3816161 ∧
    iter k 848530 ≠ iter k 7636769 ∧
    iter k 1699858 ≠ iter k 15298721 ∧
    iter k 3397906 ≠ iter k 30581153 ∧
    iter k 6794002 ≠ iter k 61146017 ∧
    iter k 868904722 ≠ iter k 7820142497 ∧
    iter k 3474747154 ≠ iter k 31272724385 ∧
    iter k 27799088914 ≠ iter k 250191800225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ368
