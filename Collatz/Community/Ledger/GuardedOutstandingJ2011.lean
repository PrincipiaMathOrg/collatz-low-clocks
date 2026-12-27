set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2011.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2011, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2011 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2011.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2011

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










/-- Cell 0 at j = 2011: u = 0 + 2011*2 = 4022, B = 2316754, arrivals 126/137. -/
theorem cell0_arrivals :
    iter 126 2316754 = 1 ∧ iter 137 20850785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2316754 ↔ P 20850785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2316754 ≠ iter k 20850785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2011: u = 1 + 2011*4 = 8045, B = 4634002, arrivals 108/211. -/
theorem cell1_arrivals :
    iter 108 4634002 = 1 ∧ iter 211 41706017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4634002 ↔ P 41706017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4634002 ≠ iter k 41706017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2011: u = 7 + 2011*8 = 16095, B = 9270802, arrivals 147/193. -/
theorem cell2_arrivals :
    iter 147 9270802 = 1 ∧ iter 193 83437217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9270802 ↔ P 83437217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 9270802 = iter 192 83437217 := by
  decide +kernel
/-- Cell 3 at j = 2011: u = 11 + 2011*16 = 32187, B = 18539794, arrivals 75/156. -/
theorem cell3_arrivals :
    iter 75 18539794 = 1 ∧ iter 156 166858145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18539794 ↔ P 166858145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18539794 ≠ iter k 166858145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2011: u = 19 + 2011*32 = 64371, B = 37077778, arrivals 130/111. -/
theorem cell4_arrivals :
    iter 130 37077778 = 1 ∧ iter 111 333700001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37077778 ↔ P 333700001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37077778 ≠ iter k 333700001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2011: u = 3 + 2011*64 = 128707, B = 74135314, arrivals 93/158. -/
theorem cell5_arrivals :
    iter 93 74135314 = 1 ∧ iter 158 667217825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74135314 ↔ P 667217825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74135314 ≠ iter k 667217825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2011: u = 99 + 2011*128 = 257507, B = 148324114, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 148324114 = 1 ∧ iter 113 1334917025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148324114 ↔ P 1334917025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 2822204. -/
theorem cell6_meet : iter 39 148324114 = iter 39 1334917025 := by
  decide +kernel
/-- Cell 7 at j = 2011: u = 35 + 2011*256 = 514851, B = 296554258, arrivals 217/217. -/
theorem cell7_arrivals :
    iter 217 296554258 = 1 ∧ iter 217 2668988321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296554258 ↔ P 2668988321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 338175263. -/
theorem cell7_meet : iter 22 296554258 = iter 22 2668988321 := by
  decide +kernel
/-- Cell 8 at j = 2011: u = 419 + 2011*512 = 1030051, B = 593309458, arrivals 142/96. -/
theorem cell8_arrivals :
    iter 142 593309458 = 1 ∧ iter 96 5339785121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593309458 ↔ P 5339785121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 593309458 = iter 141 5339785121 := by
  decide +kernel
/-- Cell 9 at j = 2011: u = 675 + 2011*1024 = 2059939, B = 1186524946, arrivals 162/173. -/
theorem cell9_arrivals :
    iter 162 1186524946 = 1 ∧ iter 173 10678724513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186524946 ↔ P 10678724513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1186524946 ≠ iter k 10678724513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2011: u = 163 + 2011*2048 = 4118691, B = 2372366098, arrivals 147/109. -/
theorem cell10_arrivals :
    iter 147 2372366098 = 1 ∧ iter 109 21351294881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2372366098 ↔ P 21351294881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2372366098 = iter 146 21351294881 := by
  decide +kernel
/-- Cell 11 at j = 2011: u = 1187 + 2011*4096 = 8238243, B = 4745228050, arrivals 202/175. -/
theorem cell11_arrivals :
    iter 202 4745228050 = 1 ∧ iter 175 42707052449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4745228050 ↔ P 42707052449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4745228050 ≠ iter k 42707052449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2011: u = 7331 + 2011*8192 = 16481443, B = 9493311250, arrivals 203/241. -/
theorem cell12_arrivals :
    iter 203 9493311250 = 1 ∧ iter 241 85439801249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9493311250 ↔ P 85439801249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 240, value 2. -/
theorem cell12_meet : iter 240 9493311250 = iter 240 85439801249 := by
  decide +kernel
/-- Cell 13 at j = 2011: u = 3235 + 2011*16384 = 32951459, B = 18980040466, arrivals 147/166. -/
theorem cell13_arrivals :
    iter 147 18980040466 = 1 ∧ iter 166 170820364193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18980040466 ↔ P 170820364193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18980040466 ≠ iter k 170820364193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2011: u = 11427 + 2011*32768 = 65907875, B = 37962936082, arrivals 216/205. -/
theorem cell14_arrivals :
    iter 216 37962936082 = 1 ∧ iter 205 341666424737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37962936082 ↔ P 341666424737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37962936082 ≠ iter k 341666424737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2011: u = 27811 + 2011*131072 = 263613603, B = 151841435410, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 151841435410 = 1 ∧ iter 150 1366572918689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151841435410 ↔ P 1366572918689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 300611423. -/
theorem cell16_meet : iter 28 151841435410 = iter 28 1366572918689 := by
  decide +kernel
/-- Cell 17 at j = 2011: u = 224419 + 2011*262144 = 527396003, B = 303780097810, arrivals 181/227. -/
theorem cell17_arrivals :
    iter 181 303780097810 = 1 ∧ iter 227 2734020880289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303780097810 ↔ P 2734020880289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 303780097810 = iter 226 2734020880289 := by
  decide +kernel
/-- Cell 18 at j = 2011: u = 93347 + 2011*524288 = 1054436515, B = 607355432722, arrivals 182/139. -/
theorem cell18_arrivals :
    iter 182 607355432722 = 1 ∧ iter 139 5466198894497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607355432722 ↔ P 5466198894497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 607355432722 ≠ iter k 5466198894497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2011: u = 409824419 + 2011*452984832 = 911362321571, B = 524944697224978, arrivals 176/252. -/
theorem cell28_arrivals :
    iter 176 524944697224978 = 1 ∧ iter 252 4724502275024801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524944697224978 ↔ P 4724502275024801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 524944697224978 = iter 251 4724502275024801 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2011: [0, 1, 3, 4, 5, 9, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2316754 ≠ iter k 20850785 ∧
    iter k 4634002 ≠ iter k 41706017 ∧
    iter k 18539794 ≠ iter k 166858145 ∧
    iter k 37077778 ≠ iter k 333700001 ∧
    iter k 74135314 ≠ iter k 667217825 ∧
    iter k 1186524946 ≠ iter k 10678724513 ∧
    iter k 4745228050 ≠ iter k 42707052449 ∧
    iter k 18980040466 ≠ iter k 170820364193 ∧
    iter k 37962936082 ≠ iter k 341666424737 ∧
    iter k 607355432722 ≠ iter k 5466198894497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2011
