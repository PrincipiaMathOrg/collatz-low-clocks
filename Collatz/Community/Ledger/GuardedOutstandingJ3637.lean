set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3637.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3637, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3637 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3637.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3637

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










/-- Cell 0 at j = 3637: u = 0 + 3637*2 = 7274, B = 4189906, arrivals 149/119. -/
theorem cell0_arrivals :
    iter 149 4189906 = 1 ∧ iter 119 37709153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4189906 ↔ P 37709153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4189906 = iter 148 37709153 := by
  decide +kernel
/-- Cell 1 at j = 3637: u = 1 + 3637*4 = 14549, B = 8380306, arrivals 93/123. -/
theorem cell1_arrivals :
    iter 93 8380306 = 1 ∧ iter 123 75422753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8380306 ↔ P 75422753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 8380306 = iter 122 75422753 := by
  decide +kernel
/-- Cell 2 at j = 3637: u = 7 + 3637*8 = 29103, B = 16763410, arrivals 235/197. -/
theorem cell2_arrivals :
    iter 235 16763410 = 1 ∧ iter 197 150870689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16763410 ↔ P 150870689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 234, value 2. -/
theorem cell2_meet : iter 234 16763410 = iter 234 150870689 := by
  decide +kernel
/-- Cell 3 at j = 3637: u = 11 + 3637*16 = 58203, B = 33525010, arrivals 122/179. -/
theorem cell3_arrivals :
    iter 122 33525010 = 1 ∧ iter 179 301725089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33525010 ↔ P 301725089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33525010 ≠ iter k 301725089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3637: u = 19 + 3637*32 = 116403, B = 67048210, arrivals 199/199. -/
theorem cell4_arrivals :
    iter 199 67048210 = 1 ∧ iter 199 603433889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67048210 ↔ P 603433889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 86, value 23042. -/
theorem cell4_meet : iter 86 67048210 = iter 86 603433889 := by
  decide +kernel
/-- Cell 5 at j = 3637: u = 3 + 3637*64 = 232771, B = 134076178, arrivals 97/173. -/
theorem cell5_arrivals :
    iter 97 134076178 = 1 ∧ iter 173 1206685601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134076178 ↔ P 1206685601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 134076178 = iter 172 1206685601 := by
  decide +kernel
/-- Cell 6 at j = 3637: u = 99 + 3637*128 = 465635, B = 268205842, arrivals 125/239. -/
theorem cell6_arrivals :
    iter 125 268205842 = 1 ∧ iter 239 2413852577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268205842 ↔ P 2413852577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 238, value 2. -/
theorem cell6_meet : iter 238 268205842 = iter 238 2413852577 := by
  decide +kernel
/-- Cell 7 at j = 3637: u = 35 + 3637*256 = 931107, B = 536317714, arrivals 156/99. -/
theorem cell7_arrivals :
    iter 156 536317714 = 1 ∧ iter 99 4826859425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536317714 ↔ P 4826859425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 536317714 ≠ iter k 4826859425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3637: u = 419 + 3637*512 = 1862563, B = 1072836370, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1072836370 = 1 ∧ iter 184 9655527329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072836370 ↔ P 9655527329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 36290045. -/
theorem cell8_meet : iter 35 1072836370 = iter 35 9655527329 := by
  decide +kernel
/-- Cell 9 at j = 3637: u = 675 + 3637*1024 = 3724963, B = 2145578770, arrivals 204/185. -/
theorem cell9_arrivals :
    iter 204 2145578770 = 1 ∧ iter 185 19310208929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2145578770 ↔ P 19310208929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2145578770 ≠ iter k 19310208929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3637: u = 163 + 3637*2048 = 7448739, B = 4290473746, arrivals 197/224. -/
theorem cell10_arrivals :
    iter 197 4290473746 = 1 ∧ iter 224 38614263713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4290473746 ↔ P 38614263713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4290473746 ≠ iter k 38614263713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3637: u = 1187 + 3637*4096 = 14898339, B = 8581443346, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8581443346 = 1 ∧ iter 130 77232990113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8581443346 ↔ P 77232990113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 26939. -/
theorem cell11_meet : iter 69 8581443346 = iter 69 77232990113 := by
  decide +kernel
/-- Cell 12 at j = 3637: u = 7331 + 3637*8192 = 29801635, B = 17165741842, arrivals 245/199. -/
theorem cell12_arrivals :
    iter 245 17165741842 = 1 ∧ iter 199 154491676577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17165741842 ↔ P 154491676577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 17165741842 = iter 244 154491676577 := by
  decide +kernel
/-- Cell 13 at j = 3637: u = 3235 + 3637*16384 = 59591843, B = 34324901650, arrivals 143/105. -/
theorem cell13_arrivals :
    iter 143 34324901650 = 1 ∧ iter 105 308924114849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34324901650 ↔ P 308924114849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 34324901650 = iter 142 308924114849 := by
  decide +kernel
/-- Cell 14 at j = 3637: u = 11427 + 3637*32768 = 119188643, B = 68652658450, arrivals 209/247. -/
theorem cell14_arrivals :
    iter 209 68652658450 = 1 ∧ iter 247 617873926049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68652658450 ↔ P 617873926049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 68652658450 = iter 246 617873926049 := by
  decide +kernel
/-- Cell 16 at j = 3637: u = 27811 + 3637*131072 = 476736675, B = 274600324882, arrivals 135/173. -/
theorem cell16_arrivals :
    iter 135 274600324882 = 1 ∧ iter 173 2471402923937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274600324882 ↔ P 2471402923937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 274600324882 = iter 172 2471402923937 := by
  decide +kernel
/-- Cell 17 at j = 3637: u = 224419 + 3637*262144 = 953642147, B = 549297876754, arrivals 109/212. -/
theorem cell17_arrivals :
    iter 109 549297876754 = 1 ∧ iter 212 4943680890785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549297876754 ↔ P 4943680890785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 549297876754 ≠ iter k 4943680890785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3637: u = 93347 + 3637*524288 = 1906928803, B = 1098390990610, arrivals 167/297. -/
theorem cell18_arrivals :
    iter 167 1098390990610 = 1 ∧ iter 297 9885518915489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098390990610 ↔ P 9885518915489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 296, value 2. -/
theorem cell18_meet : iter 296 1098390990610 = iter 296 9885518915489 := by
  decide +kernel
/-- Cell 28 at j = 3637: u = 409824419 + 3637*452984832 = 1647915658403, B = 949199419240210, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 949199419240210 = 1 ∧ iter 264 8542794773161889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949199419240210 ↔ P 8542794773161889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 111485649287. -/
theorem cell28_meet : iter 40 949199419240210 = iter 40 8542794773161889 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3637: [3, 7, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33525010 ≠ iter k 301725089 ∧
    iter k 536317714 ≠ iter k 4826859425 ∧
    iter k 2145578770 ≠ iter k 19310208929 ∧
    iter k 4290473746 ≠ iter k 38614263713 ∧
    iter k 549297876754 ≠ iter k 4943680890785 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3637
