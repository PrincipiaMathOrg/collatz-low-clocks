set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2353.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2353, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2353 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2353.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2353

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










/-- Cell 0 at j = 2353: u = 0 + 2353*2 = 4706, B = 2710738, arrivals 77/131. -/
theorem cell0_arrivals :
    iter 77 2710738 = 1 ∧ iter 131 24396641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2710738 ↔ P 24396641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2710738 = iter 130 24396641 := by
  decide +kernel
/-- Cell 1 at j = 2353: u = 1 + 2353*4 = 9413, B = 5421970, arrivals 78/86. -/
theorem cell1_arrivals :
    iter 78 5421970 = 1 ∧ iter 86 48797729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5421970 ↔ P 48797729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 5421970 = iter 85 48797729 := by
  decide +kernel
/-- Cell 2 at j = 2353: u = 7 + 2353*8 = 18831, B = 10846738, arrivals 63/133. -/
theorem cell2_arrivals :
    iter 63 10846738 = 1 ∧ iter 133 97620641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10846738 ↔ P 97620641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 10846738 = iter 132 97620641 := by
  decide +kernel
/-- Cell 3 at j = 2353: u = 11 + 2353*16 = 37659, B = 21691666, arrivals 88/134. -/
theorem cell3_arrivals :
    iter 88 21691666 = 1 ∧ iter 134 195224993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21691666 ↔ P 195224993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 21691666 = iter 133 195224993 := by
  decide +kernel
/-- Cell 4 at j = 2353: u = 19 + 2353*32 = 75315, B = 43381522, arrivals 89/97. -/
theorem cell4_arrivals :
    iter 89 43381522 = 1 ∧ iter 97 390433697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43381522 ↔ P 390433697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 43381522 = iter 96 390433697 := by
  decide +kernel
/-- Cell 5 at j = 2353: u = 3 + 2353*64 = 150595, B = 86742802, arrivals 166/155. -/
theorem cell5_arrivals :
    iter 166 86742802 = 1 ∧ iter 155 780685217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86742802 ↔ P 780685217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86742802 ≠ iter k 780685217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2353: u = 99 + 2353*128 = 301283, B = 173539090, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 173539090 = 1 ∧ iter 91 1561851809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173539090 ↔ P 1561851809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 18552665. -/
theorem cell6_meet : iter 27 173539090 = iter 27 1561851809 := by
  decide +kernel
/-- Cell 7 at j = 2353: u = 35 + 2353*256 = 602403, B = 346984210, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 346984210 = 1 ∧ iter 157 3122857889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346984210 ↔ P 3122857889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 52106402. -/
theorem cell7_meet : iter 17 346984210 = iter 17 3122857889 := by
  decide +kernel
/-- Cell 8 at j = 2353: u = 419 + 2353*512 = 1205155, B = 694169362, arrivals 196/196. -/
theorem cell8_arrivals :
    iter 196 694169362 = 1 ∧ iter 196 6247524257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694169362 ↔ P 6247524257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 58636676. -/
theorem cell8_meet : iter 21 694169362 = iter 21 6247524257 := by
  decide +kernel
/-- Cell 9 at j = 2353: u = 675 + 2353*1024 = 2410147, B = 1388244754, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1388244754 = 1 ∧ iter 140 12494202785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1388244754 ↔ P 12494202785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 58632707. -/
theorem cell9_meet : iter 22 1388244754 = iter 22 12494202785 := by
  decide +kernel
/-- Cell 10 at j = 2353: u = 163 + 2353*2048 = 4819107, B = 2775805714, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 2775805714 = 1 ∧ iter 141 24982251425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2775805714 ↔ P 24982251425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 3713627. -/
theorem cell10_meet : iter 46 2775805714 = iter 46 24982251425 := by
  decide +kernel
/-- Cell 11 at j = 2353: u = 1187 + 2353*4096 = 9639075, B = 5552107282, arrivals 199/169. -/
theorem cell11_arrivals :
    iter 199 5552107282 = 1 ∧ iter 169 49968965537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5552107282 ↔ P 49968965537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5552107282 = iter 198 49968965537 := by
  decide +kernel
/-- Cell 12 at j = 2353: u = 7331 + 2353*8192 = 19283107, B = 11107069714, arrivals 73/200. -/
theorem cell12_arrivals :
    iter 73 11107069714 = 1 ∧ iter 200 99963627425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11107069714 ↔ P 99963627425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11107069714 ≠ iter k 99963627425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2353: u = 3235 + 2353*16384 = 38554787, B = 22207557394, arrivals 106/144. -/
theorem cell13_arrivals :
    iter 106 22207557394 = 1 ∧ iter 144 199868016545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22207557394 ↔ P 199868016545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 22207557394 = iter 143 199868016545 := by
  decide +kernel
/-- Cell 14 at j = 2353: u = 11427 + 2353*32768 = 77114531, B = 44417969938, arrivals 229/175. -/
theorem cell14_arrivals :
    iter 229 44417969938 = 1 ∧ iter 175 399761729441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44417969938 ↔ P 399761729441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 44417969938 = iter 228 399761729441 := by
  decide +kernel
/-- Cell 16 at j = 2353: u = 27811 + 2353*131072 = 308440227, B = 177661570834, arrivals 242/196. -/
theorem cell16_arrivals :
    iter 242 177661570834 = 1 ∧ iter 196 1598954137505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177661570834 ↔ P 1598954137505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 241, value 2. -/
theorem cell16_meet : iter 241 177661570834 = iter 241 1598954137505 := by
  decide +kernel
/-- Cell 17 at j = 2353: u = 224419 + 2353*262144 = 617049251, B = 355420368658, arrivals 186/251. -/
theorem cell17_arrivals :
    iter 186 355420368658 = 1 ∧ iter 251 3198783317921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355420368658 ↔ P 3198783317921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 355420368658 ≠ iter k 3198783317921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2353: u = 93347 + 2353*524288 = 1233743011, B = 710635974418, arrivals 252/179. -/
theorem cell18_arrivals :
    iter 252 710635974418 = 1 ∧ iter 179 6395723769761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710635974418 ↔ P 6395723769761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 710635974418 ≠ iter k 6395723769761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2353: u = 409824419 + 2353*452984832 = 1066283134115, B = 614179085250322, arrivals 211/257. -/
theorem cell28_arrivals :
    iter 211 614179085250322 = 1 ∧ iter 257 5527611767252897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614179085250322 ↔ P 5527611767252897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 614179085250322 = iter 256 5527611767252897 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2353: [5, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 86742802 ≠ iter k 780685217 ∧
    iter k 11107069714 ≠ iter k 99963627425 ∧
    iter k 355420368658 ≠ iter k 3198783317921 ∧
    iter k 710635974418 ≠ iter k 6395723769761 :=
  ⟨cell5_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2353
