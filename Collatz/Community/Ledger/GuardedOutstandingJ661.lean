set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 661.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 661, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 661 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 661.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ661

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










/-- Cell 0 at j = 661: u = 0 + 661*2 = 1322, B = 761554, arrivals 56/56. -/
theorem cell0_arrivals :
    iter 56 761554 = 1 ∧ iter 56 6853985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761554 ↔ P 6853985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 227. -/
theorem cell0_meet : iter 45 761554 = iter 45 6853985 := by
  decide +kernel
/-- Cell 1 at j = 661: u = 1 + 661*4 = 2645, B = 1523602, arrivals 57/89. -/
theorem cell1_arrivals :
    iter 57 1523602 = 1 ∧ iter 89 13712417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1523602 ↔ P 13712417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 1523602 = iter 88 13712417 := by
  decide +kernel
/-- Cell 2 at j = 661: u = 7 + 661*8 = 5295, B = 3050002, arrivals 158/90. -/
theorem cell2_arrivals :
    iter 158 3050002 = 1 ∧ iter 90 27450017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3050002 ↔ P 27450017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 157, value 2. -/
theorem cell2_meet : iter 157 3050002 = iter 157 27450017 := by
  decide +kernel
/-- Cell 3 at j = 661: u = 11 + 661*16 = 10587, B = 6098194, arrivals 59/59. -/
theorem cell3_arrivals :
    iter 59 6098194 = 1 ∧ iter 59 54883745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6098194 ↔ P 54883745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 128. -/
theorem cell3_meet : iter 52 6098194 = iter 52 54883745 := by
  decide +kernel
/-- Cell 4 at j = 661: u = 19 + 661*32 = 21171, B = 12194578, arrivals 76/130. -/
theorem cell4_arrivals :
    iter 76 12194578 = 1 ∧ iter 130 109751201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12194578 ↔ P 109751201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 12194578 = iter 129 109751201 := by
  decide +kernel
/-- Cell 5 at j = 661: u = 3 + 661*64 = 42307, B = 24368914, arrivals 112/131. -/
theorem cell5_arrivals :
    iter 112 24368914 = 1 ∧ iter 131 219320225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24368914 ↔ P 219320225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24368914 ≠ iter k 219320225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 661: u = 99 + 661*128 = 84707, B = 48791314, arrivals 116/94. -/
theorem cell6_arrivals :
    iter 116 48791314 = 1 ∧ iter 94 439121825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48791314 ↔ P 439121825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 115, value 2. -/
theorem cell6_meet : iter 115 48791314 = iter 115 439121825 := by
  decide +kernel
/-- Cell 7 at j = 661: u = 35 + 661*256 = 169251, B = 97488658, arrivals 63/171. -/
theorem cell7_arrivals :
    iter 63 97488658 = 1 ∧ iter 171 877397921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97488658 ↔ P 877397921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 170, value 2. -/
theorem cell7_meet : iter 170 97488658 = iter 170 877397921 := by
  decide +kernel
/-- Cell 8 at j = 661: u = 419 + 661*512 = 338851, B = 195178258, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 195178258 = 1 ∧ iter 96 1756604321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195178258 ↔ P 1756604321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 8243381. -/
theorem cell8_meet : iter 22 195178258 = iter 22 1756604321 := by
  decide +kernel
/-- Cell 9 at j = 661: u = 675 + 661*1024 = 677539, B = 390262546, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 390262546 = 1 ∧ iter 162 3512362913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390262546 ↔ P 3512362913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 2126. -/
theorem cell9_meet : iter 111 390262546 = iter 111 3512362913 := by
  decide +kernel
/-- Cell 10 at j = 661: u = 163 + 661*2048 = 1353891, B = 779841298, arrivals 174/201. -/
theorem cell10_arrivals :
    iter 174 779841298 = 1 ∧ iter 201 7018571681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779841298 ↔ P 7018571681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 779841298 ≠ iter k 7018571681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 661: u = 1187 + 661*4096 = 2708643, B = 1560178450, arrivals 175/137. -/
theorem cell11_arrivals :
    iter 175 1560178450 = 1 ∧ iter 137 14041606049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1560178450 ↔ P 14041606049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 1560178450 = iter 174 14041606049 := by
  decide +kernel
/-- Cell 12 at j = 661: u = 7331 + 661*8192 = 5422243, B = 3123212050, arrivals 92/168. -/
theorem cell12_arrivals :
    iter 92 3123212050 = 1 ∧ iter 168 28108908449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3123212050 ↔ P 28108908449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 3123212050 = iter 167 28108908449 := by
  decide +kernel
/-- Cell 13 at j = 661: u = 3235 + 661*16384 = 10833059, B = 6239842066, arrivals 131/177. -/
theorem cell13_arrivals :
    iter 131 6239842066 = 1 ∧ iter 177 56158578593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6239842066 ↔ P 56158578593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 6239842066 = iter 176 56158578593 := by
  decide +kernel
/-- Cell 14 at j = 661: u = 11427 + 661*32768 = 21671075, B = 12482539282, arrivals 243/178. -/
theorem cell14_arrivals :
    iter 243 12482539282 = 1 ∧ iter 178 112342853537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12482539282 ↔ P 112342853537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12482539282 ≠ iter k 112342853537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 661: u = 27811 + 661*131072 = 86666403, B = 49919848210, arrivals 134/123. -/
theorem cell16_arrivals :
    iter 134 49919848210 = 1 ∧ iter 123 449278633889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49919848210 ↔ P 449278633889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49919848210 ≠ iter k 449278633889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 661: u = 224419 + 661*262144 = 173501603, B = 99936923410, arrivals 284/173. -/
theorem cell17_arrivals :
    iter 284 99936923410 = 1 ∧ iter 173 899432310689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99936923410 ↔ P 899432310689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 99936923410 ≠ iter k 899432310689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 661: u = 93347 + 661*524288 = 346647715, B = 199669083922, arrivals 182/239. -/
theorem cell18_arrivals :
    iter 182 199669083922 = 1 ∧ iter 239 1797021755297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199669083922 ↔ P 1797021755297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 199669083922 ≠ iter k 1797021755297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 661: u = 409824419 + 661*452984832 = 299832798371, B = 172703691861778, arrivals 252/198. -/
theorem cell28_arrivals :
    iter 252 172703691861778 = 1 ∧ iter 198 1554333226756001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172703691861778 ↔ P 1554333226756001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 172703691861778 = iter 251 1554333226756001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 661: [5, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24368914 ≠ iter k 219320225 ∧
    iter k 779841298 ≠ iter k 7018571681 ∧
    iter k 12482539282 ≠ iter k 112342853537 ∧
    iter k 49919848210 ≠ iter k 449278633889 ∧
    iter k 99936923410 ≠ iter k 899432310689 ∧
    iter k 199669083922 ≠ iter k 1797021755297 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ661
