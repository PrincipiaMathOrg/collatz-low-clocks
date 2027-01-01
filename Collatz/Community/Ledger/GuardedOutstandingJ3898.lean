set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3898.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3898, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3898 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3898.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3898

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










/-- Cell 0 at j = 3898: u = 0 + 3898*2 = 7796, B = 4490578, arrivals 81/160. -/
theorem cell0_arrivals :
    iter 81 4490578 = 1 ∧ iter 160 40415201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4490578 ↔ P 40415201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4490578 ≠ iter k 40415201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3898: u = 1 + 3898*4 = 15593, B = 8981650, arrivals 93/93. -/
theorem cell1_arrivals :
    iter 93 8981650 = 1 ∧ iter 93 80834849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8981650 ↔ P 80834849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 1080236. -/
theorem cell1_meet : iter 30 8981650 = iter 30 80834849 := by
  decide +kernel
/-- Cell 2 at j = 3898: u = 7 + 3898*8 = 31191, B = 17966098, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 17966098 = 1 ∧ iter 94 161694881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17966098 ↔ P 161694881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 20. -/
theorem cell2_meet : iter 88 17966098 = iter 88 161694881 := by
  decide +kernel
/-- Cell 3 at j = 3898: u = 11 + 3898*16 = 62379, B = 35930386, arrivals 95/111. -/
theorem cell3_arrivals :
    iter 95 35930386 = 1 ∧ iter 111 323373473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35930386 ↔ P 323373473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 35930386 = iter 110 323373473 := by
  decide +kernel
/-- Cell 4 at j = 3898: u = 19 + 3898*32 = 124755, B = 71858962, arrivals 142/96. -/
theorem cell4_arrivals :
    iter 142 71858962 = 1 ∧ iter 96 646730657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71858962 ↔ P 646730657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 71858962 = iter 141 646730657 := by
  decide +kernel
/-- Cell 5 at j = 3898: u = 3 + 3898*64 = 249475, B = 143697682, arrivals 170/162. -/
theorem cell5_arrivals :
    iter 170 143697682 = 1 ∧ iter 162 1293279137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143697682 ↔ P 1293279137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 143697682 = iter 169 1293279137 := by
  decide +kernel
/-- Cell 6 at j = 3898: u = 99 + 3898*128 = 499043, B = 287448850, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 287448850 = 1 ∧ iter 87 2587039649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287448850 ↔ P 2587039649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 30730493. -/
theorem cell6_meet : iter 27 287448850 = iter 27 2587039649 := by
  decide +kernel
/-- Cell 7 at j = 3898: u = 35 + 3898*256 = 997923, B = 574803730, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 574803730 = 1 ∧ iter 115 5173233569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574803730 ↔ P 5173233569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 35, value 58330388. -/
theorem cell7_meet : iter 35 574803730 = iter 35 5173233569 := by
  decide +kernel
/-- Cell 8 at j = 3898: u = 419 + 3898*512 = 1996195, B = 1149808402, arrivals 100/84. -/
theorem cell8_arrivals :
    iter 100 1149808402 = 1 ∧ iter 84 10348275617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149808402 ↔ P 10348275617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 99, value 2. -/
theorem cell8_meet : iter 99 1149808402 = iter 99 10348275617 := by
  decide +kernel
/-- Cell 9 at j = 3898: u = 675 + 3898*1024 = 3992227, B = 2299522834, arrivals 193/185. -/
theorem cell9_arrivals :
    iter 193 2299522834 = 1 ∧ iter 185 20695705505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2299522834 ↔ P 20695705505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2299522834 = iter 192 20695705505 := by
  decide +kernel
/-- Cell 10 at j = 3898: u = 163 + 3898*2048 = 7983267, B = 4598361874, arrivals 148/202. -/
theorem cell10_arrivals :
    iter 148 4598361874 = 1 ∧ iter 202 41385256865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4598361874 ↔ P 41385256865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 4598361874 = iter 201 41385256865 := by
  decide +kernel
/-- Cell 11 at j = 3898: u = 1187 + 3898*4096 = 15967395, B = 9197219602, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9197219602 = 1 ∧ iter 119 82774976417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9197219602 ↔ P 82774976417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 553080089. -/
theorem cell11_meet : iter 31 9197219602 = iter 31 82774976417 := by
  decide +kernel
/-- Cell 12 at j = 3898: u = 7331 + 3898*8192 = 31939747, B = 18397294354, arrivals 88/169. -/
theorem cell12_arrivals :
    iter 88 18397294354 = 1 ∧ iter 169 165575649185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18397294354 ↔ P 165575649185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18397294354 ≠ iter k 165575649185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3898: u = 3235 + 3898*16384 = 63868067, B = 36788006674, arrivals 262/273. -/
theorem cell13_arrivals :
    iter 262 36788006674 = 1 ∧ iter 273 331092060065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36788006674 ↔ P 331092060065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36788006674 ≠ iter k 331092060065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3898: u = 11427 + 3898*32768 = 127741091, B = 73578868498, arrivals 106/190. -/
theorem cell14_arrivals :
    iter 106 73578868498 = 1 ∧ iter 190 662209816481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73578868498 ↔ P 662209816481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 73578868498 = iter 189 662209816481 := by
  decide +kernel
/-- Cell 16 at j = 3898: u = 27811 + 3898*131072 = 510946467, B = 294305165074, arrivals 154/135. -/
theorem cell16_arrivals :
    iter 154 294305165074 = 1 ∧ iter 135 2648746485665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294305165074 ↔ P 2648746485665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 294305165074 ≠ iter k 2648746485665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3898: u = 224419 + 3898*262144 = 1022061731, B = 588707557138, arrivals 109/331. -/
theorem cell17_arrivals :
    iter 109 588707557138 = 1 ∧ iter 331 5298368014241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588707557138 ↔ P 5298368014241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 330, value 2. -/
theorem cell17_meet : iter 330 588707557138 = iter 330 5298368014241 := by
  decide +kernel
/-- Cell 18 at j = 3898: u = 93347 + 3898*524288 = 2043767971, B = 1177210351378, arrivals 278/278. -/
theorem cell18_arrivals :
    iter 278 1177210351378 = 1 ∧ iter 278 10594893162401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177210351378 ↔ P 10594893162401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 103, value 20250398. -/
theorem cell18_meet : iter 103 1177210351378 = iter 103 10594893162401 := by
  decide +kernel
/-- Cell 28 at j = 3898: u = 409824419 + 3898*452984832 = 1766144699555, B = 1017299346943762, arrivals 199/218. -/
theorem cell28_arrivals :
    iter 199 1017299346943762 = 1 ∧ iter 218 9155694122493857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017299346943762 ↔ P 9155694122493857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1017299346943762 ≠ iter k 9155694122493857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3898: [0, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4490578 ≠ iter k 40415201 ∧
    iter k 18397294354 ≠ iter k 165575649185 ∧
    iter k 36788006674 ≠ iter k 331092060065 ∧
    iter k 294305165074 ≠ iter k 2648746485665 ∧
    iter k 1017299346943762 ≠ iter k 9155694122493857 :=
  ⟨cell0_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3898
