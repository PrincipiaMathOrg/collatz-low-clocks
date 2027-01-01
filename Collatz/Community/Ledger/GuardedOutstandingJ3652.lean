set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3652.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3652, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3652 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3652.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3652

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










/-- Cell 0 at j = 3652: u = 0 + 3652*2 = 7304, B = 4207186, arrivals 73/149. -/
theorem cell0_arrivals :
    iter 73 4207186 = 1 ∧ iter 149 37864673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4207186 ↔ P 37864673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4207186 = iter 148 37864673 := by
  decide +kernel
/-- Cell 1 at j = 3652: u = 1 + 3652*4 = 14609, B = 8414866, arrivals 112/93. -/
theorem cell1_arrivals :
    iter 112 8414866 = 1 ∧ iter 93 75733793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8414866 ↔ P 75733793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8414866 ≠ iter k 75733793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3652: u = 7 + 3652*8 = 29223, B = 16832530, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 16832530 = 1 ∧ iter 151 151492769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16832530 ↔ P 151492769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 337412. -/
theorem cell2_meet : iter 31 16832530 = iter 31 151492769 := by
  decide +kernel
/-- Cell 3 at j = 3652: u = 11 + 3652*16 = 58443, B = 33663250, arrivals 125/90. -/
theorem cell3_arrivals :
    iter 125 33663250 = 1 ∧ iter 90 302969249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33663250 ↔ P 302969249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33663250 ≠ iter k 302969249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3652: u = 19 + 3652*32 = 116883, B = 67324690, arrivals 161/142. -/
theorem cell4_arrivals :
    iter 161 67324690 = 1 ∧ iter 142 605922209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67324690 ↔ P 605922209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67324690 ≠ iter k 605922209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3652: u = 3 + 3652*64 = 233731, B = 134629138, arrivals 173/143. -/
theorem cell5_arrivals :
    iter 173 134629138 = 1 ∧ iter 143 1211662241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134629138 ↔ P 1211662241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 134629138 = iter 172 1211662241 := by
  decide +kernel
/-- Cell 6 at j = 3652: u = 99 + 3652*128 = 467555, B = 269311762, arrivals 79/79. -/
theorem cell6_arrivals :
    iter 79 269311762 = 1 ∧ iter 79 2423805857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269311762 ↔ P 2423805857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 5687210. -/
theorem cell6_meet : iter 23 269311762 = iter 23 2423805857 := by
  decide +kernel
/-- Cell 7 at j = 3652: u = 35 + 3652*256 = 934947, B = 538529554, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 538529554 = 1 ∧ iter 99 4846765985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538529554 ↔ P 4846765985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53913764. -/
theorem cell7_meet : iter 16 538529554 = iter 16 4846765985 := by
  decide +kernel
/-- Cell 8 at j = 3652: u = 419 + 3652*512 = 1870243, B = 1077260050, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 1077260050 = 1 ∧ iter 95 9695340449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077260050 ↔ P 9695340449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 1012214. -/
theorem cell8_meet : iter 37 1077260050 = iter 37 9695340449 := by
  decide +kernel
/-- Cell 9 at j = 3652: u = 675 + 3652*1024 = 3740323, B = 2154426130, arrivals 128/234. -/
theorem cell9_arrivals :
    iter 128 2154426130 = 1 ∧ iter 234 19389835169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2154426130 ↔ P 19389835169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 233, value 2. -/
theorem cell9_meet : iter 233 2154426130 = iter 233 19389835169 := by
  decide +kernel
/-- Cell 10 at j = 3652: u = 163 + 3652*2048 = 7479459, B = 4308168466, arrivals 159/178. -/
theorem cell10_arrivals :
    iter 159 4308168466 = 1 ∧ iter 178 38773516193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4308168466 ↔ P 38773516193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4308168466 ≠ iter k 38773516193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3652: u = 1187 + 3652*4096 = 14959779, B = 8616832786, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8616832786 = 1 ∧ iter 198 77551495073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8616832786 ↔ P 77551495073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 204712373. -/
theorem cell11_meet : iter 26 8616832786 = iter 26 77551495073 := by
  decide +kernel
/-- Cell 12 at j = 3652: u = 7331 + 3652*8192 = 29924515, B = 17236520722, arrivals 161/183. -/
theorem cell12_arrivals :
    iter 161 17236520722 = 1 ∧ iter 183 155128686497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17236520722 ↔ P 155128686497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 17236520722 = iter 182 155128686497 := by
  decide +kernel
/-- Cell 13 at j = 3652: u = 3235 + 3652*16384 = 59837603, B = 34466459410, arrivals 208/208. -/
theorem cell13_arrivals :
    iter 208 34466459410 = 1 ∧ iter 208 310198134689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34466459410 ↔ P 310198134689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 30494. -/
theorem cell13_meet : iter 158 34466459410 = iter 158 310198134689 := by
  decide +kernel
/-- Cell 14 at j = 3652: u = 11427 + 3652*32768 = 119680163, B = 68935773970, arrivals 101/174. -/
theorem cell14_arrivals :
    iter 101 68935773970 = 1 ∧ iter 174 620421965729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68935773970 ↔ P 620421965729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68935773970 ≠ iter k 620421965729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3652: u = 27811 + 3652*131072 = 478702755, B = 275732786962, arrivals 203/146. -/
theorem cell16_arrivals :
    iter 203 275732786962 = 1 ∧ iter 146 2481595082657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275732786962 ↔ P 2481595082657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 275732786962 ≠ iter k 2481595082657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3652: u = 224419 + 3652*262144 = 957574307, B = 551562800914, arrivals 139/220. -/
theorem cell17_arrivals :
    iter 139 551562800914 = 1 ∧ iter 220 4964065208225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551562800914 ↔ P 4964065208225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 551562800914 ≠ iter k 4964065208225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3652: u = 93347 + 3652*524288 = 1914793123, B = 1102920838930, arrivals 156/205. -/
theorem cell18_arrivals :
    iter 156 1102920838930 = 1 ∧ iter 205 9926287550369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102920838930 ↔ P 9926287550369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1102920838930 ≠ iter k 9926287550369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3652: u = 409824419 + 3652*452984832 = 1654710430883, B = 953113208188690, arrivals 191/183. -/
theorem cell28_arrivals :
    iter 191 953113208188690 = 1 ∧ iter 183 8578018873698209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953113208188690 ↔ P 8578018873698209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 953113208188690 = iter 190 8578018873698209 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3652: [1, 3, 4, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8414866 ≠ iter k 75733793 ∧
    iter k 33663250 ≠ iter k 302969249 ∧
    iter k 67324690 ≠ iter k 605922209 ∧
    iter k 4308168466 ≠ iter k 38773516193 ∧
    iter k 68935773970 ≠ iter k 620421965729 ∧
    iter k 275732786962 ≠ iter k 2481595082657 ∧
    iter k 551562800914 ≠ iter k 4964065208225 ∧
    iter k 1102920838930 ≠ iter k 9926287550369 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3652
