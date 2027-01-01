set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3247.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3247, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3247 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3247.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3247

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










/-- Cell 0 at j = 3247: u = 0 + 3247*2 = 6494, B = 3740626, arrivals 68/114. -/
theorem cell0_arrivals :
    iter 68 3740626 = 1 ∧ iter 114 33665633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3740626 ↔ P 33665633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3740626 = iter 113 33665633 := by
  decide +kernel
/-- Cell 1 at j = 3247: u = 1 + 3247*4 = 12989, B = 7481746, arrivals 134/161. -/
theorem cell1_arrivals :
    iter 134 7481746 = 1 ∧ iter 161 67335713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7481746 ↔ P 67335713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7481746 ≠ iter k 67335713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3247: u = 7 + 3247*8 = 25983, B = 14966290, arrivals 135/176. -/
theorem cell2_arrivals :
    iter 135 14966290 = 1 ∧ iter 176 134696609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14966290 ↔ P 134696609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14966290 ≠ iter k 134696609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3247: u = 11 + 3247*16 = 51963, B = 29930770, arrivals 117/163. -/
theorem cell3_arrivals :
    iter 117 29930770 = 1 ∧ iter 163 269376929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29930770 ↔ P 269376929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 29930770 = iter 162 269376929 := by
  decide +kernel
/-- Cell 4 at j = 3247: u = 19 + 3247*32 = 103923, B = 59859730, arrivals 164/137. -/
theorem cell4_arrivals :
    iter 164 59859730 = 1 ∧ iter 137 538737569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59859730 ↔ P 538737569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59859730 ≠ iter k 538737569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3247: u = 3 + 3247*64 = 207811, B = 119699218, arrivals 165/95. -/
theorem cell5_arrivals :
    iter 165 119699218 = 1 ∧ iter 95 1077292961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119699218 ↔ P 1077292961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 119699218 = iter 164 1077292961 := by
  decide +kernel
/-- Cell 6 at j = 3247: u = 99 + 3247*128 = 415715, B = 239451922, arrivals 158/96. -/
theorem cell6_arrivals :
    iter 158 239451922 = 1 ∧ iter 96 2155067297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239451922 ↔ P 2155067297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 239451922 = iter 157 2155067297 := by
  decide +kernel
/-- Cell 7 at j = 3247: u = 35 + 3247*256 = 831267, B = 478809874, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 478809874 = 1 ∧ iter 181 4309288865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478809874 ↔ P 4309288865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 107853869. -/
theorem cell7_meet : iter 18 478809874 = iter 18 4309288865 := by
  decide +kernel
/-- Cell 8 at j = 3247: u = 419 + 3247*512 = 1662883, B = 957820690, arrivals 160/122. -/
theorem cell8_arrivals :
    iter 160 957820690 = 1 ∧ iter 122 8620386209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957820690 ↔ P 8620386209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 957820690 = iter 159 8620386209 := by
  decide +kernel
/-- Cell 9 at j = 3247: u = 675 + 3247*1024 = 3325603, B = 1915547410, arrivals 142/77. -/
theorem cell9_arrivals :
    iter 142 1915547410 = 1 ∧ iter 77 17239926689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1915547410 ↔ P 17239926689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1915547410 ≠ iter k 17239926689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3247: u = 163 + 3247*2048 = 6650019, B = 3830411026, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 3830411026 = 1 ∧ iter 100 34473699233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3830411026 ↔ P 34473699233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 452. -/
theorem cell10_meet : iter 88 3830411026 = iter 88 34473699233 := by
  decide +kernel
/-- Cell 11 at j = 3247: u = 1187 + 3247*4096 = 13300899, B = 7661317906, arrivals 171/101. -/
theorem cell11_arrivals :
    iter 171 7661317906 = 1 ∧ iter 101 68951861153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7661317906 ↔ P 68951861153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 7661317906 = iter 170 68951861153 := by
  decide +kernel
/-- Cell 12 at j = 3247: u = 7331 + 3247*8192 = 26606755, B = 15325490962, arrivals 164/186. -/
theorem cell12_arrivals :
    iter 164 15325490962 = 1 ∧ iter 186 137929418657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15325490962 ↔ P 137929418657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 15325490962 = iter 185 137929418657 := by
  decide +kernel
/-- Cell 13 at j = 3247: u = 3235 + 3247*16384 = 53202083, B = 30644399890, arrivals 138/154. -/
theorem cell13_arrivals :
    iter 138 30644399890 = 1 ∧ iter 154 275799599009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30644399890 ↔ P 275799599009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30644399890 = iter 153 275799599009 := by
  decide +kernel
/-- Cell 14 at j = 3247: u = 11427 + 3247*32768 = 106409123, B = 61291654930, arrivals 147/204. -/
theorem cell14_arrivals :
    iter 147 61291654930 = 1 ∧ iter 204 551624894369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61291654930 ↔ P 551624894369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61291654930 ≠ iter k 551624894369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3247: u = 27811 + 3247*131072 = 425618595, B = 245156310802, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 245156310802 = 1 ∧ iter 168 2206406797217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245156310802 ↔ P 2206406797217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 18221312. -/
theorem cell16_meet : iter 47 245156310802 = iter 47 2206406797217 := by
  decide +kernel
/-- Cell 17 at j = 3247: u = 224419 + 3247*262144 = 851405987, B = 490409848594, arrivals 215/131. -/
theorem cell17_arrivals :
    iter 215 490409848594 = 1 ∧ iter 131 4413688637345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490409848594 ↔ P 4413688637345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 490409848594 = iter 214 4413688637345 := by
  decide +kernel
/-- Cell 18 at j = 3247: u = 93347 + 3247*524288 = 1702456483, B = 980614934290, arrivals 159/208. -/
theorem cell18_arrivals :
    iter 159 980614934290 = 1 ∧ iter 208 8825534408609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980614934290 ↔ P 8825534408609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 980614934290 ≠ iter k 8825534408609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3247: u = 409824419 + 3247*452984832 = 1471251573923, B = 847440906579730, arrivals 251/175. -/
theorem cell28_arrivals :
    iter 251 847440906579730 = 1 ∧ iter 175 7626968159217569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847440906579730 ↔ P 7626968159217569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 847440906579730 = iter 250 7626968159217569 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3247: [1, 2, 4, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7481746 ≠ iter k 67335713 ∧
    iter k 14966290 ≠ iter k 134696609 ∧
    iter k 59859730 ≠ iter k 538737569 ∧
    iter k 1915547410 ≠ iter k 17239926689 ∧
    iter k 61291654930 ≠ iter k 551624894369 ∧
    iter k 980614934290 ≠ iter k 8825534408609 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3247
