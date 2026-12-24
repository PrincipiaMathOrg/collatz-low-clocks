set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2179.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2179, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2179 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2179.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2179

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










/-- Cell 0 at j = 2179: u = 0 + 2179*2 = 4358, B = 2510290, arrivals 134/107. -/
theorem cell0_arrivals :
    iter 134 2510290 = 1 ∧ iter 107 22592609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2510290 ↔ P 22592609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2510290 ≠ iter k 22592609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2179: u = 1 + 2179*4 = 8717, B = 5021074, arrivals 89/78. -/
theorem cell1_arrivals :
    iter 89 5021074 = 1 ∧ iter 78 45189665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5021074 ↔ P 45189665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5021074 ≠ iter k 45189665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2179: u = 7 + 2179*8 = 17439, B = 10044946, arrivals 182/93. -/
theorem cell2_arrivals :
    iter 182 10044946 = 1 ∧ iter 93 90404513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10044946 ↔ P 90404513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10044946 ≠ iter k 90404513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2179: u = 11 + 2179*16 = 34875, B = 20088082, arrivals 118/107. -/
theorem cell3_arrivals :
    iter 118 20088082 = 1 ∧ iter 107 180792737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20088082 ↔ P 180792737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20088082 ≠ iter k 180792737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2179: u = 19 + 2179*32 = 69747, B = 40174354, arrivals 111/165. -/
theorem cell4_arrivals :
    iter 111 40174354 = 1 ∧ iter 165 361569185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40174354 ↔ P 361569185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 40174354 = iter 164 361569185 := by
  decide +kernel
/-- Cell 5 at j = 2179: u = 3 + 2179*64 = 139459, B = 80328466, arrivals 139/112. -/
theorem cell5_arrivals :
    iter 139 80328466 = 1 ∧ iter 112 722956193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80328466 ↔ P 722956193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80328466 ≠ iter k 722956193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2179: u = 99 + 2179*128 = 279011, B = 160710418, arrivals 194/83. -/
theorem cell6_arrivals :
    iter 194 160710418 = 1 ∧ iter 83 1446393761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160710418 ↔ P 1446393761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 160710418 ≠ iter k 1446393761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2179: u = 35 + 2179*256 = 557859, B = 321326866, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 321326866 = 1 ∧ iter 187 2891941793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321326866 ↔ P 2891941793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 27512885. -/
theorem cell7_meet : iter 40 321326866 = iter 40 2891941793 := by
  decide +kernel
/-- Cell 8 at j = 2179: u = 419 + 2179*512 = 1116067, B = 642854674, arrivals 85/99. -/
theorem cell8_arrivals :
    iter 85 642854674 = 1 ∧ iter 99 5785692065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642854674 ↔ P 5785692065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 2. -/
theorem cell8_meet : iter 98 642854674 = iter 98 5785692065 := by
  decide +kernel
/-- Cell 9 at j = 2179: u = 675 + 2179*1024 = 2231971, B = 1285615378, arrivals 143/170. -/
theorem cell9_arrivals :
    iter 143 1285615378 = 1 ∧ iter 170 11570538401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1285615378 ↔ P 11570538401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1285615378 ≠ iter k 11570538401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2179: u = 163 + 2179*2048 = 4462755, B = 2570546962, arrivals 190/190. -/
theorem cell10_arrivals :
    iter 190 2570546962 = 1 ∧ iter 190 23134922657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2570546962 ↔ P 23134922657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 20. -/
theorem cell10_meet : iter 184 2570546962 = iter 184 23134922657 := by
  decide +kernel
/-- Cell 11 at j = 2179: u = 1187 + 2179*4096 = 8926371, B = 5141589778, arrivals 191/134. -/
theorem cell11_arrivals :
    iter 191 5141589778 = 1 ∧ iter 134 46274308001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5141589778 ↔ P 46274308001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5141589778 ≠ iter k 46274308001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2179: u = 7331 + 2179*8192 = 17857699, B = 10286034706, arrivals 138/200. -/
theorem cell12_arrivals :
    iter 138 10286034706 = 1 ∧ iter 200 92574312353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10286034706 ↔ P 92574312353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 10286034706 = iter 199 92574312353 := by
  decide +kernel
/-- Cell 13 at j = 2179: u = 3235 + 2179*16384 = 35703971, B = 20565487378, arrivals 250/250. -/
theorem cell13_arrivals :
    iter 250 20565487378 = 1 ∧ iter 250 185089386401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20565487378 ↔ P 185089386401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 260870078. -/
theorem cell13_meet : iter 38 20565487378 = iter 38 185089386401 := by
  decide +kernel
/-- Cell 14 at j = 2179: u = 11427 + 2179*32768 = 71412899, B = 41133829906, arrivals 137/175. -/
theorem cell14_arrivals :
    iter 137 41133829906 = 1 ∧ iter 175 370204469153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41133829906 ↔ P 370204469153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 41133829906 = iter 174 370204469153 := by
  decide +kernel
/-- Cell 16 at j = 2179: u = 27811 + 2179*131072 = 285633699, B = 164525010706, arrivals 242/169. -/
theorem cell16_arrivals :
    iter 242 164525010706 = 1 ∧ iter 169 1480725096353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164525010706 ↔ P 1480725096353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 164525010706 ≠ iter k 1480725096353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2179: u = 224419 + 2179*262144 = 571436195, B = 329147248402, arrivals 178/143. -/
theorem cell17_arrivals :
    iter 178 329147248402 = 1 ∧ iter 143 2962325235617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329147248402 ↔ P 2962325235617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 329147248402 ≠ iter k 2962325235617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2179: u = 93347 + 2179*524288 = 1142516899, B = 658089733906, arrivals 198/255. -/
theorem cell18_arrivals :
    iter 198 658089733906 = 1 ∧ iter 255 5922807605153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658089733906 ↔ P 5922807605153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 658089733906 ≠ iter k 5922807605153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2179: u = 409824419 + 2179*452984832 = 987463773347, B = 568779133447954, arrivals 211/333. -/
theorem cell28_arrivals :
    iter 211 568779133447954 = 1 ∧ iter 333 5119012201031585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568779133447954 ↔ P 5119012201031585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 332, value 2. -/
theorem cell28_meet : iter 332 568779133447954 = iter 332 5119012201031585 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2179: [0, 1, 2, 3, 5, 6, 9, 11, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2510290 ≠ iter k 22592609 ∧
    iter k 5021074 ≠ iter k 45189665 ∧
    iter k 10044946 ≠ iter k 90404513 ∧
    iter k 20088082 ≠ iter k 180792737 ∧
    iter k 80328466 ≠ iter k 722956193 ∧
    iter k 160710418 ≠ iter k 1446393761 ∧
    iter k 1285615378 ≠ iter k 11570538401 ∧
    iter k 5141589778 ≠ iter k 46274308001 ∧
    iter k 164525010706 ≠ iter k 1480725096353 ∧
    iter k 329147248402 ≠ iter k 2962325235617 ∧
    iter k 658089733906 ≠ iter k 5922807605153 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2179
