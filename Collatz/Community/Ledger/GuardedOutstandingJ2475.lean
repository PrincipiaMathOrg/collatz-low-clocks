set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2475.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2475, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2475 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2475.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2475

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










/-- Cell 0 at j = 2475: u = 0 + 2475*2 = 4950, B = 2851282, arrivals 58/177. -/
theorem cell0_arrivals :
    iter 58 2851282 = 1 ∧ iter 177 25661537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2851282 ↔ P 25661537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2851282 ≠ iter k 25661537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2475: u = 1 + 2475*4 = 9901, B = 5703058, arrivals 124/159. -/
theorem cell1_arrivals :
    iter 124 5703058 = 1 ∧ iter 159 51327521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5703058 ↔ P 51327521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5703058 ≠ iter k 51327521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2475: u = 7 + 2475*8 = 19807, B = 11408914, arrivals 103/206. -/
theorem cell2_arrivals :
    iter 103 11408914 = 1 ∧ iter 206 102680225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11408914 ↔ P 102680225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11408914 ≠ iter k 102680225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2475: u = 11 + 2475*16 = 39611, B = 22816018, arrivals 161/96. -/
theorem cell3_arrivals :
    iter 161 22816018 = 1 ∧ iter 96 205344161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22816018 ↔ P 205344161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22816018 ≠ iter k 205344161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2475: u = 19 + 2475*32 = 79219, B = 45630226, arrivals 124/219. -/
theorem cell4_arrivals :
    iter 124 45630226 = 1 ∧ iter 219 410672033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45630226 ↔ P 410672033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45630226 ≠ iter k 410672033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2475: u = 3 + 2475*64 = 158403, B = 91240210, arrivals 125/163. -/
theorem cell5_arrivals :
    iter 125 91240210 = 1 ∧ iter 163 821161889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91240210 ↔ P 821161889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 91240210 = iter 162 821161889 := by
  decide +kernel
/-- Cell 6 at j = 2475: u = 99 + 2475*128 = 316899, B = 182533906, arrivals 107/202. -/
theorem cell6_arrivals :
    iter 107 182533906 = 1 ∧ iter 202 1642805153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182533906 ↔ P 1642805153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 182533906 ≠ iter k 1642805153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2475: u = 35 + 2475*256 = 633635, B = 364973842, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 364973842 = 1 ∧ iter 127 3284764577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364973842 ↔ P 3284764577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 184976642. -/
theorem cell7_meet : iter 20 364973842 = iter 20 3284764577 := by
  decide +kernel
/-- Cell 8 at j = 2475: u = 419 + 2475*512 = 1267619, B = 730148626, arrivals 93/204. -/
theorem cell8_arrivals :
    iter 93 730148626 = 1 ∧ iter 204 6571337633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730148626 ↔ P 6571337633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 730148626 ≠ iter k 6571337633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2475: u = 675 + 2475*1024 = 2535075, B = 1460203282, arrivals 205/132. -/
theorem cell9_arrivals :
    iter 205 1460203282 = 1 ∧ iter 132 13141829537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1460203282 ↔ P 13141829537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1460203282 ≠ iter k 13141829537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2475: u = 163 + 2475*2048 = 5068963, B = 2919722770, arrivals 111/130. -/
theorem cell10_arrivals :
    iter 111 2919722770 = 1 ∧ iter 130 26277504929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2919722770 ↔ P 26277504929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2919722770 ≠ iter k 26277504929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2475: u = 1187 + 2475*4096 = 10138787, B = 5839941394, arrivals 150/169. -/
theorem cell11_arrivals :
    iter 150 5839941394 = 1 ∧ iter 169 52559472545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5839941394 ↔ P 52559472545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5839941394 ≠ iter k 52559472545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2475: u = 7331 + 2475*8192 = 20282531, B = 11682737938, arrivals 135/132. -/
theorem cell12_arrivals :
    iter 135 11682737938 = 1 ∧ iter 132 105144641441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11682737938 ↔ P 105144641441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11682737938 ≠ iter k 105144641441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2475: u = 3235 + 2475*16384 = 40553635, B = 23358893842, arrivals 117/152. -/
theorem cell13_arrivals :
    iter 117 23358893842 = 1 ∧ iter 152 210230044577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23358893842 ↔ P 210230044577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23358893842 ≠ iter k 210230044577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2475: u = 11427 + 2475*32768 = 81112227, B = 46720642834, arrivals 118/286. -/
theorem cell14_arrivals :
    iter 118 46720642834 = 1 ∧ iter 286 420485785505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46720642834 ↔ P 420485785505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 285, value 2. -/
theorem cell14_meet : iter 285 46720642834 = iter 285 420485785505 := by
  decide +kernel
/-- Cell 16 at j = 2475: u = 27811 + 2475*131072 = 324431011, B = 186872262418, arrivals 174/136. -/
theorem cell16_arrivals :
    iter 174 186872262418 = 1 ∧ iter 136 1681850361761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186872262418 ↔ P 1681850361761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 186872262418 = iter 173 1681850361761 := by
  decide +kernel
/-- Cell 17 at j = 2475: u = 224419 + 2475*262144 = 649030819, B = 373841751826, arrivals 175/183. -/
theorem cell17_arrivals :
    iter 175 373841751826 = 1 ∧ iter 183 3364575766433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373841751826 ↔ P 3364575766433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 373841751826 = iter 182 3364575766433 := by
  decide +kernel
/-- Cell 18 at j = 2475: u = 93347 + 2475*524288 = 1297706147, B = 747478740754, arrivals 122/203. -/
theorem cell18_arrivals :
    iter 122 747478740754 = 1 ∧ iter 203 6727308666785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747478740754 ↔ P 6727308666785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 747478740754 ≠ iter k 6727308666785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2475: u = 409824419 + 2475*452984832 = 1121547283619, B = 646011235364626, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 646011235364626 = 1 ∧ iter 208 5814101118281633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646011235364626 ↔ P 5814101118281633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 151751003132. -/
theorem cell28_meet : iter 39 646011235364626 = iter 39 5814101118281633 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 2475: [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2851282 ≠ iter k 25661537 ∧
    iter k 5703058 ≠ iter k 51327521 ∧
    iter k 11408914 ≠ iter k 102680225 ∧
    iter k 22816018 ≠ iter k 205344161 ∧
    iter k 45630226 ≠ iter k 410672033 ∧
    iter k 182533906 ≠ iter k 1642805153 ∧
    iter k 730148626 ≠ iter k 6571337633 ∧
    iter k 1460203282 ≠ iter k 13141829537 ∧
    iter k 2919722770 ≠ iter k 26277504929 ∧
    iter k 5839941394 ≠ iter k 52559472545 ∧
    iter k 11682737938 ≠ iter k 105144641441 ∧
    iter k 23358893842 ≠ iter k 210230044577 ∧
    iter k 747478740754 ≠ iter k 6727308666785 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2475
