set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2867.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2867, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2867 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2867.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2867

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










/-- Cell 0 at j = 2867: u = 0 + 2867*2 = 5734, B = 3302866, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3302866 = 1 ∧ iter 98 29725793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3302866 ↔ P 29725793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 264827. -/
theorem cell0_meet : iter 29 3302866 = iter 29 29725793 := by
  decide +kernel
/-- Cell 1 at j = 2867: u = 1 + 2867*4 = 11469, B = 6606226, arrivals 99/137. -/
theorem cell1_arrivals :
    iter 99 6606226 = 1 ∧ iter 137 59456033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6606226 ↔ P 59456033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6606226 = iter 136 59456033 := by
  decide +kernel
/-- Cell 2 at j = 2867: u = 7 + 2867*8 = 22943, B = 13215250, arrivals 111/100. -/
theorem cell2_arrivals :
    iter 111 13215250 = 1 ∧ iter 100 118937249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13215250 ↔ P 118937249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13215250 ≠ iter k 118937249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2867: u = 11 + 2867*16 = 45883, B = 26428690, arrivals 112/223. -/
theorem cell3_arrivals :
    iter 112 26428690 = 1 ∧ iter 223 237858209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26428690 ↔ P 237858209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26428690 ≠ iter k 237858209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2867: u = 19 + 2867*32 = 91763, B = 52855570, arrivals 113/140. -/
theorem cell4_arrivals :
    iter 113 52855570 = 1 ∧ iter 140 475700129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52855570 ↔ P 475700129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52855570 ≠ iter k 475700129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2867: u = 3 + 2867*64 = 183491, B = 105690898, arrivals 103/133. -/
theorem cell5_arrivals :
    iter 103 105690898 = 1 ∧ iter 133 951218081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105690898 ↔ P 951218081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 105690898 = iter 132 951218081 := by
  decide +kernel
/-- Cell 6 at j = 2867: u = 99 + 2867*128 = 367075, B = 211435282, arrivals 115/150. -/
theorem cell6_arrivals :
    iter 115 211435282 = 1 ∧ iter 150 1902917537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211435282 ↔ P 1902917537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 211435282 ≠ iter k 1902917537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2867: u = 35 + 2867*256 = 733987, B = 422776594, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 422776594 = 1 ∧ iter 143 3804989345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422776594 ↔ P 3804989345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 142848218. -/
theorem cell7_meet : iter 19 422776594 = iter 19 3804989345 := by
  decide +kernel
/-- Cell 8 at j = 2867: u = 419 + 2867*512 = 1468323, B = 845754130, arrivals 163/120. -/
theorem cell8_arrivals :
    iter 163 845754130 = 1 ∧ iter 120 7611787169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845754130 ↔ P 7611787169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 845754130 ≠ iter k 7611787169 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2867: u = 675 + 2867*1024 = 2936483, B = 1691414290, arrivals 118/145. -/
theorem cell9_arrivals :
    iter 118 1691414290 = 1 ∧ iter 145 15222728609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1691414290 ↔ P 15222728609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1691414290 ≠ iter k 15222728609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2867: u = 163 + 2867*2048 = 5871779, B = 3382144786, arrivals 127/108. -/
theorem cell10_arrivals :
    iter 127 3382144786 = 1 ∧ iter 108 30439303073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3382144786 ↔ P 30439303073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3382144786 ≠ iter k 30439303073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2867: u = 1187 + 2867*4096 = 11744419, B = 6764785426, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6764785426 = 1 ∧ iter 166 60883068833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6764785426 ↔ P 60883068833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 120944. -/
theorem cell11_meet : iter 76 6764785426 = iter 76 60883068833 := by
  decide +kernel
/-- Cell 12 at j = 2867: u = 7331 + 2867*8192 = 23493795, B = 13532426002, arrivals 110/137. -/
theorem cell12_arrivals :
    iter 110 13532426002 = 1 ∧ iter 137 121791834017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13532426002 ↔ P 121791834017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13532426002 ≠ iter k 121791834017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2867: u = 3235 + 2867*16384 = 46976163, B = 27058269970, arrivals 157/160. -/
theorem cell13_arrivals :
    iter 157 27058269970 = 1 ∧ iter 160 243524429729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27058269970 ↔ P 243524429729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27058269970 ≠ iter k 243524429729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2867: u = 11427 + 2867*32768 = 93957283, B = 54119395090, arrivals 142/161. -/
theorem cell14_arrivals :
    iter 142 54119395090 = 1 ∧ iter 161 487074555809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54119395090 ↔ P 487074555809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54119395090 ≠ iter k 487074555809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2867: u = 27811 + 2867*131072 = 375811235, B = 216467271442, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 216467271442 = 1 ∧ iter 152 1948205442977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216467271442 ↔ P 1948205442977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 2169563960. -/
theorem cell16_meet : iter 32 216467271442 = iter 32 1948205442977 := by
  decide +kernel
/-- Cell 17 at j = 2867: u = 224419 + 2867*262144 = 751791267, B = 433031769874, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 433031769874 = 1 ∧ iter 172 3897285928865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433031769874 ↔ P 3897285928865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 57413. -/
theorem cell17_meet : iter 91 433031769874 = iter 91 3897285928865 := by
  decide +kernel
/-- Cell 18 at j = 2867: u = 93347 + 2867*524288 = 1503227043, B = 865858776850, arrivals 238/143. -/
theorem cell18_arrivals :
    iter 238 865858776850 = 1 ∧ iter 143 7792728991649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865858776850 ↔ P 7792728991649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 865858776850 ≠ iter k 7792728991649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2867: u = 409824419 + 2867*452984832 = 1299117337763, B = 748291586551570, arrivals 262/205. -/
theorem cell28_arrivals :
    iter 262 748291586551570 = 1 ∧ iter 205 6734624278964129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748291586551570 ↔ P 6734624278964129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 748291586551570 ≠ iter k 6734624278964129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 2867: [2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13215250 ≠ iter k 118937249 ∧
    iter k 26428690 ≠ iter k 237858209 ∧
    iter k 52855570 ≠ iter k 475700129 ∧
    iter k 211435282 ≠ iter k 1902917537 ∧
    iter k 845754130 ≠ iter k 7611787169 ∧
    iter k 1691414290 ≠ iter k 15222728609 ∧
    iter k 3382144786 ≠ iter k 30439303073 ∧
    iter k 13532426002 ≠ iter k 121791834017 ∧
    iter k 27058269970 ≠ iter k 243524429729 ∧
    iter k 54119395090 ≠ iter k 487074555809 ∧
    iter k 865858776850 ≠ iter k 7792728991649 ∧
    iter k 748291586551570 ≠ iter k 6734624278964129 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2867
