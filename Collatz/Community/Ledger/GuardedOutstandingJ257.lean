set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 257.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 257, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 257 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 257.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ257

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










/-- Cell 0 at j = 257: u = 0 + 257*2 = 514, B = 296146, arrivals 123/96. -/
theorem cell0_arrivals :
    iter 123 296146 = 1 ∧ iter 96 2665313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296146 ↔ P 2665313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 296146 ≠ iter k 2665313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 257: u = 1 + 257*4 = 1029, B = 592786, arrivals 40/143. -/
theorem cell1_arrivals :
    iter 40 592786 = 1 ∧ iter 143 5335073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592786 ↔ P 5335073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 592786 ≠ iter k 5335073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 257: u = 7 + 257*8 = 2063, B = 1188370, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 1188370 = 1 ∧ iter 114 10695329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188370 ↔ P 10695329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 17867. -/
theorem cell2_meet : iter 33 1188370 = iter 33 10695329 := by
  decide +kernel
/-- Cell 3 at j = 257: u = 11 + 257*16 = 4123, B = 2374930, arrivals 180/83. -/
theorem cell3_arrivals :
    iter 180 2374930 = 1 ∧ iter 83 21374369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2374930 ↔ P 21374369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2374930 ≠ iter k 21374369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 257: u = 19 + 257*32 = 8243, B = 4748050, arrivals 116/173. -/
theorem cell4_arrivals :
    iter 116 4748050 = 1 ∧ iter 173 42732449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4748050 ↔ P 42732449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4748050 ≠ iter k 42732449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 257: u = 3 + 257*64 = 16451, B = 9475858, arrivals 174/101. -/
theorem cell5_arrivals :
    iter 174 9475858 = 1 ∧ iter 101 85282721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9475858 ↔ P 85282721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9475858 ≠ iter k 85282721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 257: u = 99 + 257*128 = 32995, B = 19005202, arrivals 102/156. -/
theorem cell6_arrivals :
    iter 102 19005202 = 1 ∧ iter 156 171046817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19005202 ↔ P 171046817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 19005202 = iter 155 171046817 := by
  decide +kernel
/-- Cell 7 at j = 257: u = 35 + 257*256 = 65827, B = 37916434, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 37916434 = 1 ∧ iter 103 341247905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37916434 ↔ P 341247905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 5693888. -/
theorem cell7_meet : iter 17 37916434 = iter 17 341247905 := by
  decide +kernel
/-- Cell 8 at j = 257: u = 419 + 257*512 = 132003, B = 76033810, arrivals 261/261. -/
theorem cell8_arrivals :
    iter 261 76033810 = 1 ∧ iter 261 684304289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76033810 ↔ P 684304289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 21676268. -/
theorem cell8_meet : iter 24 76033810 = iter 24 684304289 := by
  decide +kernel
/-- Cell 9 at j = 257: u = 675 + 257*1024 = 263843, B = 151973650, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 151973650 = 1 ∧ iter 197 1367762849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151973650 ↔ P 1367762849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 14441915. -/
theorem cell9_meet : iter 24 151973650 = iter 24 1367762849 := by
  decide +kernel
/-- Cell 10 at j = 257: u = 163 + 257*2048 = 526499, B = 303263506, arrivals 90/160. -/
theorem cell10_arrivals :
    iter 90 303263506 = 1 ∧ iter 160 2729371553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303263506 ↔ P 2729371553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 303263506 = iter 159 2729371553 := by
  decide +kernel
/-- Cell 11 at j = 257: u = 1187 + 257*4096 = 1053859, B = 607022866, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 607022866 = 1 ∧ iter 153 5463205793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607022866 ↔ P 5463205793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 5774996. -/
theorem cell11_meet : iter 40 607022866 = iter 40 5463205793 := by
  decide +kernel
/-- Cell 12 at j = 257: u = 7331 + 257*8192 = 2112675, B = 1216900882, arrivals 92/192. -/
theorem cell12_arrivals :
    iter 92 1216900882 = 1 ∧ iter 192 10952107937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216900882 ↔ P 10952107937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 1216900882 = iter 191 10952107937 := by
  decide +kernel
/-- Cell 13 at j = 257: u = 3235 + 257*16384 = 4213923, B = 2427219730, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 2427219730 = 1 ∧ iter 125 21844977569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2427219730 ↔ P 21844977569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 130187. -/
theorem cell13_meet : iter 76 2427219730 = iter 76 21844977569 := by
  decide +kernel
/-- Cell 14 at j = 257: u = 11427 + 257*32768 = 8432803, B = 4857294610, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 4857294610 = 1 ∧ iter 210 43715651489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4857294610 ↔ P 43715651489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 27479. -/
theorem cell14_meet : iter 84 4857294610 = iter 84 43715651489 := by
  decide +kernel
/-- Cell 16 at j = 257: u = 27811 + 257*131072 = 33713315, B = 19418869522, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 19418869522 = 1 ∧ iter 185 174769825697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19418869522 ↔ P 174769825697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 119, value 47. -/
theorem cell16_meet : iter 119 19418869522 = iter 119 174769825697 := by
  decide +kernel
/-- Cell 17 at j = 257: u = 224419 + 257*262144 = 67595427, B = 38934966034, arrivals 97/97. -/
theorem cell17_arrivals :
    iter 97 38934966034 = 1 ∧ iter 97 350414694305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38934966034 ↔ P 350414694305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 11459. -/
theorem cell17_meet : iter 74 38934966034 = iter 74 350414694305 := by
  decide +kernel
/-- Cell 18 at j = 257: u = 93347 + 257*524288 = 134835363, B = 77665169170, arrivals 187/168. -/
theorem cell18_arrivals :
    iter 187 77665169170 = 1 ∧ iter 168 698986522529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77665169170 ↔ P 698986522529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 77665169170 ≠ iter k 698986522529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 257: u = 409824419 + 257*452984832 = 116826926243, B = 67292309516050, arrivals 238/257. -/
theorem cell28_arrivals :
    iter 238 67292309516050 = 1 ∧ iter 257 605630785644449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67292309516050 ↔ P 605630785644449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 67292309516050 ≠ iter k 605630785644449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 257: [0, 1, 3, 4, 5, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 296146 ≠ iter k 2665313 ∧
    iter k 592786 ≠ iter k 5335073 ∧
    iter k 2374930 ≠ iter k 21374369 ∧
    iter k 4748050 ≠ iter k 42732449 ∧
    iter k 9475858 ≠ iter k 85282721 ∧
    iter k 77665169170 ≠ iter k 698986522529 ∧
    iter k 67292309516050 ≠ iter k 605630785644449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ257
