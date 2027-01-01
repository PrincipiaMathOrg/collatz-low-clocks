set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3471.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3471, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3471 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3471.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3471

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










/-- Cell 0 at j = 3471: u = 0 + 3471*2 = 6942, B = 3998674, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 3998674 = 1 ∧ iter 111 35988065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3998674 ↔ P 35988065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 304337. -/
theorem cell0_meet : iter 37 3998674 = iter 37 35988065 := by
  decide +kernel
/-- Cell 1 at j = 3471: u = 1 + 3471*4 = 13885, B = 7997842, arrivals 169/169. -/
theorem cell1_arrivals :
    iter 169 7997842 = 1 ∧ iter 169 71980577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7997842 ↔ P 71980577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 47. -/
theorem cell1_meet : iter 103 7997842 = iter 103 71980577 := by
  decide +kernel
/-- Cell 2 at j = 3471: u = 7 + 3471*8 = 27775, B = 15998482, arrivals 97/170. -/
theorem cell2_arrivals :
    iter 97 15998482 = 1 ∧ iter 170 143986337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15998482 ↔ P 143986337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15998482 ≠ iter k 143986337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3471: u = 11 + 3471*16 = 55547, B = 31995154, arrivals 114/166. -/
theorem cell3_arrivals :
    iter 114 31995154 = 1 ∧ iter 166 287956385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31995154 ↔ P 287956385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 31995154 = iter 165 287956385 := by
  decide +kernel
/-- Cell 4 at j = 3471: u = 19 + 3471*32 = 111091, B = 63988498, arrivals 172/99. -/
theorem cell4_arrivals :
    iter 172 63988498 = 1 ∧ iter 99 575896481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63988498 ↔ P 575896481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63988498 ≠ iter k 575896481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3471: u = 3 + 3471*64 = 222147, B = 127956754, arrivals 192/135. -/
theorem cell5_arrivals :
    iter 192 127956754 = 1 ∧ iter 135 1151610785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127956754 ↔ P 1151610785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127956754 ≠ iter k 1151610785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3471: u = 99 + 3471*128 = 444387, B = 255966994, arrivals 120/174. -/
theorem cell6_arrivals :
    iter 120 255966994 = 1 ∧ iter 174 2303702945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255966994 ↔ P 2303702945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 255966994 = iter 173 2303702945 := by
  decide +kernel
/-- Cell 7 at j = 3471: u = 35 + 3471*256 = 888611, B = 511840018, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 511840018 = 1 ∧ iter 156 4606560161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511840018 ↔ P 4606560161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 115294043. -/
theorem cell7_meet : iter 18 511840018 = iter 18 4606560161 := by
  decide +kernel
/-- Cell 8 at j = 3471: u = 419 + 3471*512 = 1777571, B = 1023880978, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1023880978 = 1 ∧ iter 176 9214928801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023880978 ↔ P 9214928801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 47. -/
theorem cell8_meet : iter 110 1023880978 = iter 110 9214928801 := by
  decide +kernel
/-- Cell 9 at j = 3471: u = 675 + 3471*1024 = 3554979, B = 2047667986, arrivals 104/88. -/
theorem cell9_arrivals :
    iter 104 2047667986 = 1 ∧ iter 88 18429011873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2047667986 ↔ P 18429011873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 2047667986 = iter 103 18429011873 := by
  decide +kernel
/-- Cell 10 at j = 3471: u = 163 + 3471*2048 = 7108771, B = 4094652178, arrivals 89/189. -/
theorem cell10_arrivals :
    iter 89 4094652178 = 1 ∧ iter 189 36851869601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4094652178 ↔ P 36851869601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 4094652178 = iter 188 36851869601 := by
  decide +kernel
/-- Cell 11 at j = 3471: u = 1187 + 3471*4096 = 14218403, B = 8189800210, arrivals 179/90. -/
theorem cell11_arrivals :
    iter 179 8189800210 = 1 ∧ iter 90 73708201889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8189800210 ↔ P 73708201889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8189800210 ≠ iter k 73708201889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3471: u = 7331 + 3471*8192 = 28441763, B = 16382455570, arrivals 91/199. -/
theorem cell12_arrivals :
    iter 91 16382455570 = 1 ∧ iter 199 147442100129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16382455570 ↔ P 147442100129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16382455570 = iter 198 147442100129 := by
  decide +kernel
/-- Cell 13 at j = 3471: u = 3235 + 3471*16384 = 56872099, B = 32758329106, arrivals 181/143. -/
theorem cell13_arrivals :
    iter 181 32758329106 = 1 ∧ iter 143 294824961953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32758329106 ↔ P 294824961953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 32758329106 = iter 180 294824961953 := by
  decide +kernel
/-- Cell 14 at j = 3471: u = 11427 + 3471*32768 = 113749155, B = 65519513362, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 65519513362 = 1 ∧ iter 177 589675620257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65519513362 ↔ P 589675620257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 148, value 3017. -/
theorem cell14_meet : iter 148 65519513362 = iter 148 589675620257 := by
  decide +kernel
/-- Cell 16 at j = 3471: u = 27811 + 3471*131072 = 454978723, B = 262067744530, arrivals 95/165. -/
theorem cell16_arrivals :
    iter 95 262067744530 = 1 ∧ iter 165 2358609700769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262067744530 ↔ P 2358609700769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 262067744530 = iter 164 2358609700769 := by
  decide +kernel
/-- Cell 17 at j = 3471: u = 224419 + 3471*262144 = 910126243, B = 524232716050, arrivals 147/204. -/
theorem cell17_arrivals :
    iter 147 524232716050 = 1 ∧ iter 204 4718094444449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524232716050 ↔ P 4718094444449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 524232716050 ≠ iter k 4718094444449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3471: u = 93347 + 3471*524288 = 1819896995, B = 1048260669202, arrivals 181/186. -/
theorem cell18_arrivals :
    iter 181 1048260669202 = 1 ∧ iter 186 9434346022817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048260669202 ↔ P 9434346022817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1048260669202 ≠ iter k 9434346022817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3471: u = 409824419 + 3471*452984832 = 1572720176291, B = 905886821543698, arrivals 313/313. -/
theorem cell28_arrivals :
    iter 313 905886821543698 = 1 ∧ iter 313 8152981393893281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905886821543698 ↔ P 8152981393893281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 2498927147. -/
theorem cell28_meet : iter 131 905886821543698 = iter 131 8152981393893281 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3471: [2, 4, 5, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15998482 ≠ iter k 143986337 ∧
    iter k 63988498 ≠ iter k 575896481 ∧
    iter k 127956754 ≠ iter k 1151610785 ∧
    iter k 8189800210 ≠ iter k 73708201889 ∧
    iter k 524232716050 ≠ iter k 4718094444449 ∧
    iter k 1048260669202 ≠ iter k 9434346022817 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3471
