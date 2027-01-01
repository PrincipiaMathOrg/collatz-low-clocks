set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3381.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3381, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3381 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3381.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3381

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










/-- Cell 0 at j = 3381: u = 0 + 3381*2 = 6762, B = 3894994, arrivals 76/103. -/
theorem cell0_arrivals :
    iter 76 3894994 = 1 ∧ iter 103 35054945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3894994 ↔ P 35054945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3894994 ≠ iter k 35054945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3381: u = 1 + 3381*4 = 13525, B = 7790482, arrivals 115/134. -/
theorem cell1_arrivals :
    iter 115 7790482 = 1 ∧ iter 134 70114337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7790482 ↔ P 70114337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7790482 ≠ iter k 70114337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3381: u = 7 + 3381*8 = 27055, B = 15583762, arrivals 86/208. -/
theorem cell2_arrivals :
    iter 86 15583762 = 1 ∧ iter 208 140253857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15583762 ↔ P 140253857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 15583762 = iter 207 140253857 := by
  decide +kernel
/-- Cell 3 at j = 3381: u = 11 + 3381*16 = 54107, B = 31165714, arrivals 71/117. -/
theorem cell3_arrivals :
    iter 71 31165714 = 1 ∧ iter 117 280491425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31165714 ↔ P 280491425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 31165714 = iter 116 280491425 := by
  decide +kernel
/-- Cell 4 at j = 3381: u = 19 + 3381*32 = 108211, B = 62329618, arrivals 153/137. -/
theorem cell4_arrivals :
    iter 153 62329618 = 1 ∧ iter 137 560966561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62329618 ↔ P 560966561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 62329618 = iter 152 560966561 := by
  decide +kernel
/-- Cell 5 at j = 3381: u = 3 + 3381*64 = 216387, B = 124638994, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 124638994 = 1 ∧ iter 108 1121750945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124638994 ↔ P 1121750945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 592886. -/
theorem cell5_meet : iter 41 124638994 = iter 41 1121750945 := by
  decide +kernel
/-- Cell 6 at j = 3381: u = 99 + 3381*128 = 432867, B = 249331474, arrivals 239/212. -/
theorem cell6_arrivals :
    iter 239 249331474 = 1 ∧ iter 212 2243983265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249331474 ↔ P 2243983265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 249331474 ≠ iter k 2243983265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3381: u = 35 + 3381*256 = 865571, B = 498568978, arrivals 186/110. -/
theorem cell7_arrivals :
    iter 186 498568978 = 1 ∧ iter 110 4487120801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498568978 ↔ P 4487120801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 498568978 = iter 185 4487120801 := by
  decide +kernel
/-- Cell 8 at j = 3381: u = 419 + 3381*512 = 1731491, B = 997338898, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 997338898 = 1 ∧ iter 111 8976050081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997338898 ↔ P 8976050081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 94776176. -/
theorem cell8_meet : iter 24 997338898 = iter 24 8976050081 := by
  decide +kernel
/-- Cell 9 at j = 3381: u = 675 + 3381*1024 = 3462819, B = 1994583826, arrivals 180/123. -/
theorem cell9_arrivals :
    iter 180 1994583826 = 1 ∧ iter 123 17951254433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1994583826 ↔ P 17951254433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1994583826 ≠ iter k 17951254433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3381: u = 163 + 3381*2048 = 6924451, B = 3988483858, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 3988483858 = 1 ∧ iter 113 35896354721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3988483858 ↔ P 35896354721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 4232. -/
theorem cell10_meet : iter 88 3988483858 = iter 88 35896354721 := by
  decide +kernel
/-- Cell 11 at j = 3381: u = 1187 + 3381*4096 = 13849763, B = 7977463570, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7977463570 = 1 ∧ iter 117 71797172129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7977463570 ↔ P 71797172129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 88, value 8462. -/
theorem cell11_meet : iter 88 7977463570 = iter 88 71797172129 := by
  decide +kernel
/-- Cell 12 at j = 3381: u = 7331 + 3381*8192 = 27704483, B = 15957782290, arrivals 161/218. -/
theorem cell12_arrivals :
    iter 161 15957782290 = 1 ∧ iter 218 143620040609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15957782290 ↔ P 143620040609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15957782290 ≠ iter k 143620040609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3381: u = 3235 + 3381*16384 = 55397539, B = 31908982546, arrivals 246/116. -/
theorem cell13_arrivals :
    iter 246 31908982546 = 1 ∧ iter 116 287180842913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31908982546 ↔ P 287180842913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 245, value 2. -/
theorem cell13_meet : iter 245 31908982546 = iter 245 287180842913 := by
  decide +kernel
/-- Cell 14 at j = 3381: u = 11427 + 3381*32768 = 110800035, B = 63820820242, arrivals 258/117. -/
theorem cell14_arrivals :
    iter 258 63820820242 = 1 ∧ iter 117 574387382177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63820820242 ↔ P 574387382177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63820820242 ≠ iter k 574387382177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3381: u = 27811 + 3381*131072 = 443182243, B = 255272972050, arrivals 122/287. -/
theorem cell16_arrivals :
    iter 122 255272972050 = 1 ∧ iter 287 2297456748449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255272972050 ↔ P 2297456748449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 255272972050 ≠ iter k 2297456748449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3381: u = 224419 + 3381*262144 = 886533283, B = 510643171090, arrivals 166/150. -/
theorem cell17_arrivals :
    iter 166 510643171090 = 1 ∧ iter 150 4595788539809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510643171090 ↔ P 4595788539809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 510643171090 = iter 165 4595788539809 := by
  decide +kernel
/-- Cell 18 at j = 3381: u = 93347 + 3381*524288 = 1772711075, B = 1021081579282, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 1021081579282 = 1 ∧ iter 189 9189734213537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021081579282 ↔ P 9189734213537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 12821267. -/
theorem cell18_meet : iter 67 1021081579282 = iter 67 9189734213537 := by
  decide +kernel
/-- Cell 28 at j = 3381: u = 409824419 + 3381*452984832 = 1531951541411, B = 882404087852818, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 882404087852818 = 1 ∧ iter 229 7941636790675361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882404087852818 ↔ P 7941636790675361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 233190864866. -/
theorem cell28_meet : iter 42 882404087852818 = iter 42 7941636790675361 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3381: [0, 1, 6, 9, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3894994 ≠ iter k 35054945 ∧
    iter k 7790482 ≠ iter k 70114337 ∧
    iter k 249331474 ≠ iter k 2243983265 ∧
    iter k 1994583826 ≠ iter k 17951254433 ∧
    iter k 15957782290 ≠ iter k 143620040609 ∧
    iter k 63820820242 ≠ iter k 574387382177 ∧
    iter k 255272972050 ≠ iter k 2297456748449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3381
