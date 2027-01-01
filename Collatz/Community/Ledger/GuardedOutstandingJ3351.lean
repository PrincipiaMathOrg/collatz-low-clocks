set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3351.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3351, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3351 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3351.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3351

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










/-- Cell 0 at j = 3351: u = 0 + 3351*2 = 6702, B = 3860434, arrivals 76/84. -/
theorem cell0_arrivals :
    iter 76 3860434 = 1 ∧ iter 84 34743905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3860434 ↔ P 34743905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 2. -/
theorem cell0_meet : iter 83 3860434 = iter 83 34743905 := by
  decide +kernel
/-- Cell 1 at j = 3351: u = 1 + 3351*4 = 13405, B = 7721362, arrivals 53/153. -/
theorem cell1_arrivals :
    iter 53 7721362 = 1 ∧ iter 153 69492257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7721362 ↔ P 69492257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7721362 = iter 152 69492257 := by
  decide +kernel
/-- Cell 2 at j = 3351: u = 7 + 3351*8 = 26815, B = 15445522, arrivals 181/181. -/
theorem cell2_arrivals :
    iter 181 15445522 = 1 ∧ iter 181 139009697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15445522 ↔ P 139009697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 44583635. -/
theorem cell2_meet : iter 27 15445522 = iter 27 139009697 := by
  decide +kernel
/-- Cell 3 at j = 3351: u = 11 + 3351*16 = 53627, B = 30889234, arrivals 155/125. -/
theorem cell3_arrivals :
    iter 155 30889234 = 1 ∧ iter 125 278003105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30889234 ↔ P 278003105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 30889234 = iter 154 278003105 := by
  decide +kernel
/-- Cell 4 at j = 3351: u = 19 + 3351*32 = 107251, B = 61776658, arrivals 88/126. -/
theorem cell4_arrivals :
    iter 88 61776658 = 1 ∧ iter 126 555989921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61776658 ↔ P 555989921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 61776658 = iter 125 555989921 := by
  decide +kernel
/-- Cell 5 at j = 3351: u = 3 + 3351*64 = 214467, B = 123533074, arrivals 127/89. -/
theorem cell5_arrivals :
    iter 127 123533074 = 1 ∧ iter 89 1111797665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123533074 ↔ P 1111797665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 123533074 = iter 126 1111797665 := by
  decide +kernel
/-- Cell 6 at j = 3351: u = 99 + 3351*128 = 429027, B = 247119634, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 247119634 = 1 ∧ iter 185 2224076705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247119634 ↔ P 2224076705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 10579529. -/
theorem cell6_meet : iter 41 247119634 = iter 41 2224076705 := by
  decide +kernel
/-- Cell 7 at j = 3351: u = 35 + 3351*256 = 857891, B = 494145298, arrivals 129/91. -/
theorem cell7_arrivals :
    iter 129 494145298 = 1 ∧ iter 91 4447307681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494145298 ↔ P 4447307681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 494145298 = iter 128 4447307681 := by
  decide +kernel
/-- Cell 8 at j = 3351: u = 419 + 3351*512 = 1716131, B = 988491538, arrivals 168/233. -/
theorem cell8_arrivals :
    iter 168 988491538 = 1 ∧ iter 233 8896423841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988491538 ↔ P 8896423841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 988491538 ≠ iter k 8896423841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3351: u = 675 + 3351*1024 = 3432099, B = 1976889106, arrivals 150/142. -/
theorem cell9_arrivals :
    iter 150 1976889106 = 1 ∧ iter 142 17792001953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1976889106 ↔ P 17792001953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 1976889106 = iter 149 17792001953 := by
  decide +kernel
/-- Cell 10 at j = 3351: u = 163 + 3351*2048 = 6863011, B = 3953094418, arrivals 94/94. -/
theorem cell10_arrivals :
    iter 94 3953094418 = 1 ∧ iter 94 35577849761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3953094418 ↔ P 35577849761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 1650845. -/
theorem cell10_meet : iter 35 3953094418 = iter 35 35577849761 := by
  decide +kernel
/-- Cell 11 at j = 3351: u = 1187 + 3351*4096 = 13726883, B = 7906684690, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 7906684690 = 1 ∧ iter 133 71160162209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7906684690 ↔ P 71160162209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 10577999. -/
theorem cell11_meet : iter 46 7906684690 = iter 46 71160162209 := by
  decide +kernel
/-- Cell 12 at j = 3351: u = 7331 + 3351*8192 = 27458723, B = 15816224530, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 15816224530 = 1 ∧ iter 164 142346020769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15816224530 ↔ P 142346020769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 93, value 382169. -/
theorem cell12_meet : iter 93 15816224530 = iter 93 142346020769 := by
  decide +kernel
/-- Cell 13 at j = 3351: u = 3235 + 3351*16384 = 54906019, B = 31625867026, arrivals 154/238. -/
theorem cell13_arrivals :
    iter 154 31625867026 = 1 ∧ iter 238 284632803233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31625867026 ↔ P 284632803233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 31625867026 = iter 237 284632803233 := by
  decide +kernel
/-- Cell 14 at j = 3351: u = 11427 + 3351*32768 = 109816995, B = 63254589202, arrivals 193/185. -/
theorem cell14_arrivals :
    iter 193 63254589202 = 1 ∧ iter 185 569291302817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63254589202 ↔ P 569291302817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 63254589202 = iter 192 569291302817 := by
  decide +kernel
/-- Cell 16 at j = 3351: u = 27811 + 3351*131072 = 439250083, B = 253008047890, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 253008047890 = 1 ∧ iter 138 2277072431009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253008047890 ↔ P 2277072431009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 1991. -/
theorem cell16_meet : iter 103 253008047890 = iter 103 2277072431009 := by
  decide +kernel
/-- Cell 17 at j = 3351: u = 224419 + 3351*262144 = 878668963, B = 506113322770, arrivals 196/223. -/
theorem cell17_arrivals :
    iter 196 506113322770 = 1 ∧ iter 223 4555019904929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506113322770 ↔ P 4555019904929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 506113322770 ≠ iter k 4555019904929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3351: u = 93347 + 3351*524288 = 1756982435, B = 1012021882642, arrivals 140/167. -/
theorem cell18_arrivals :
    iter 140 1012021882642 = 1 ∧ iter 167 9108196943777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012021882642 ↔ P 9108196943777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1012021882642 ≠ iter k 9108196943777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3351: u = 409824419 + 3351*452984832 = 1518361996451, B = 874576509955858, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 874576509955858 = 1 ∧ iter 191 7871188589602721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874576509955858 ↔ P 7871188589602721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 136961356538. -/
theorem cell28_meet : iter 38 874576509955858 = iter 38 7871188589602721 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3351: [8, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 988491538 ≠ iter k 8896423841 ∧
    iter k 506113322770 ≠ iter k 4555019904929 ∧
    iter k 1012021882642 ≠ iter k 9108196943777 :=
  ⟨cell8_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3351
