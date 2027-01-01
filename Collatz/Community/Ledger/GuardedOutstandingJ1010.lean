set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1010.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1010, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1010 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1010.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1010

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










/-- Cell 0 at j = 1010: u = 0 + 1010*2 = 2020, B = 1163602, arrivals 125/144. -/
theorem cell0_arrivals :
    iter 125 1163602 = 1 ∧ iter 144 10472417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163602 ↔ P 10472417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1163602 ≠ iter k 10472417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1010: u = 1 + 1010*4 = 4041, B = 2327698, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 2327698 = 1 ∧ iter 88 20949281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2327698 ↔ P 20949281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 147467. -/
theorem cell1_meet : iter 23 2327698 = iter 23 20949281 := by
  decide +kernel
/-- Cell 2 at j = 1010: u = 7 + 1010*8 = 8087, B = 4658194, arrivals 89/108. -/
theorem cell2_arrivals :
    iter 89 4658194 = 1 ∧ iter 108 41923745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4658194 ↔ P 41923745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4658194 ≠ iter k 41923745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1010: u = 11 + 1010*16 = 16171, B = 9314578, arrivals 174/63. -/
theorem cell3_arrivals :
    iter 174 9314578 = 1 ∧ iter 63 83831201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9314578 ↔ P 83831201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9314578 ≠ iter k 83831201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1010: u = 19 + 1010*32 = 32339, B = 18627346, arrivals 64/175. -/
theorem cell4_arrivals :
    iter 64 18627346 = 1 ∧ iter 175 167646113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18627346 ↔ P 167646113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18627346 ≠ iter k 167646113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1010: u = 3 + 1010*64 = 64643, B = 37234450, arrivals 138/149. -/
theorem cell5_arrivals :
    iter 138 37234450 = 1 ∧ iter 149 335110049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37234450 ↔ P 335110049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37234450 ≠ iter k 335110049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1010: u = 99 + 1010*128 = 129379, B = 74522386, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 74522386 = 1 ∧ iter 131 670701473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74522386 ↔ P 670701473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 11343665. -/
theorem cell6_meet : iter 36 74522386 = iter 36 670701473 := by
  decide +kernel
/-- Cell 7 at j = 1010: u = 35 + 1010*256 = 258595, B = 148950802, arrivals 113/75. -/
theorem cell7_arrivals :
    iter 113 148950802 = 1 ∧ iter 75 1340557217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148950802 ↔ P 1340557217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 2. -/
theorem cell7_meet : iter 112 148950802 = iter 112 1340557217 := by
  decide +kernel
/-- Cell 8 at j = 1010: u = 419 + 1010*512 = 517539, B = 298102546, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 298102546 = 1 ∧ iter 95 2682922913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298102546 ↔ P 2682922913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 50361608. -/
theorem cell8_meet : iter 20 298102546 = iter 20 2682922913 := by
  decide +kernel
/-- Cell 9 at j = 1010: u = 675 + 1010*1024 = 1034915, B = 596111122, arrivals 218/218. -/
theorem cell9_arrivals :
    iter 218 596111122 = 1 ∧ iter 218 5365000097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596111122 ↔ P 5365000097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 14161970. -/
theorem cell9_meet : iter 26 596111122 = iter 26 5365000097 := by
  decide +kernel
/-- Cell 10 at j = 1010: u = 163 + 1010*2048 = 2068643, B = 1191538450, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 1191538450 = 1 ∧ iter 173 10723846049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191538450 ↔ P 10723846049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 2125475. -/
theorem cell10_meet : iter 44 1191538450 = iter 44 10723846049 := by
  decide +kernel
/-- Cell 11 at j = 1010: u = 1187 + 1010*4096 = 4138147, B = 2383572754, arrivals 98/136. -/
theorem cell11_arrivals :
    iter 98 2383572754 = 1 ∧ iter 136 21452154785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2383572754 ↔ P 21452154785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 2383572754 = iter 135 21452154785 := by
  decide +kernel
/-- Cell 12 at j = 1010: u = 7331 + 1010*8192 = 8281251, B = 4770000658, arrivals 145/202. -/
theorem cell12_arrivals :
    iter 145 4770000658 = 1 ∧ iter 202 42930005921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4770000658 ↔ P 42930005921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4770000658 ≠ iter k 42930005921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1010: u = 3235 + 1010*16384 = 16551075, B = 9533419282, arrivals 222/138. -/
theorem cell13_arrivals :
    iter 222 9533419282 = 1 ∧ iter 138 85800773537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9533419282 ↔ P 85800773537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 9533419282 = iter 221 85800773537 := by
  decide +kernel
/-- Cell 14 at j = 1010: u = 11427 + 1010*32768 = 33107107, B = 19069693714, arrivals 120/269. -/
theorem cell14_arrivals :
    iter 120 19069693714 = 1 ∧ iter 269 171627243425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19069693714 ↔ P 171627243425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19069693714 ≠ iter k 171627243425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1010: u = 27811 + 1010*131072 = 132410531, B = 76268465938, arrivals 149/122. -/
theorem cell16_arrivals :
    iter 149 76268465938 = 1 ∧ iter 122 686416193441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76268465938 ↔ P 686416193441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 76268465938 ≠ iter k 686416193441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1010: u = 224419 + 1010*262144 = 264989859, B = 152634158866, arrivals 180/150. -/
theorem cell17_arrivals :
    iter 180 152634158866 = 1 ∧ iter 150 1373707429793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152634158866 ↔ P 1373707429793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 152634158866 = iter 179 1373707429793 := by
  decide +kernel
/-- Cell 18 at j = 1010: u = 93347 + 1010*524288 = 529624227, B = 305063554834, arrivals 203/208. -/
theorem cell18_arrivals :
    iter 203 305063554834 = 1 ∧ iter 208 2745571993505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305063554834 ↔ P 2745571993505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 305063554834 ≠ iter k 2745571993505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1010: u = 409824419 + 1010*452984832 = 457924504739, B = 263764514729746, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 263764514729746 = 1 ∧ iter 194 2373880632567713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263764514729746 ↔ P 2373880632567713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 110, value 11815841. -/
theorem cell28_meet : iter 110 263764514729746 = iter 110 2373880632567713 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1010: [0, 2, 3, 4, 5, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1163602 ≠ iter k 10472417 ∧
    iter k 4658194 ≠ iter k 41923745 ∧
    iter k 9314578 ≠ iter k 83831201 ∧
    iter k 18627346 ≠ iter k 167646113 ∧
    iter k 37234450 ≠ iter k 335110049 ∧
    iter k 4770000658 ≠ iter k 42930005921 ∧
    iter k 19069693714 ≠ iter k 171627243425 ∧
    iter k 76268465938 ≠ iter k 686416193441 ∧
    iter k 305063554834 ≠ iter k 2745571993505 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1010
