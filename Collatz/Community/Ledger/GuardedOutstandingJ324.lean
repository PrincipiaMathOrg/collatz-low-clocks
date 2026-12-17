set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 324.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 324, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 324 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 324.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ324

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










/-- Cell 0 at j = 324: u = 0 + 324*2 = 648, B = 373330, arrivals 98/163. -/
theorem cell0_arrivals :
    iter 98 373330 = 1 ∧ iter 163 3359969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373330 ↔ P 3359969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 373330 ≠ iter k 3359969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 324: u = 1 + 324*4 = 1297, B = 747154, arrivals 61/80. -/
theorem cell1_arrivals :
    iter 61 747154 = 1 ∧ iter 80 6724385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747154 ↔ P 6724385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 747154 ≠ iter k 6724385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 324: u = 7 + 324*8 = 2599, B = 1497106, arrivals 92/138. -/
theorem cell2_arrivals :
    iter 92 1497106 = 1 ∧ iter 138 13473953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1497106 ↔ P 13473953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 1497106 = iter 137 13473953 := by
  decide +kernel
/-- Cell 3 at j = 324: u = 11 + 324*16 = 5195, B = 2992402, arrivals 204/177. -/
theorem cell3_arrivals :
    iter 204 2992402 = 1 ∧ iter 177 26931617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2992402 ↔ P 26931617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2992402 ≠ iter k 26931617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 324: u = 19 + 324*32 = 10387, B = 5982994, arrivals 56/205. -/
theorem cell4_arrivals :
    iter 56 5982994 = 1 ∧ iter 205 53846945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5982994 ↔ P 53846945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5982994 ≠ iter k 53846945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 324: u = 3 + 324*64 = 20739, B = 11945746, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 11945746 = 1 ∧ iter 141 107511713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11945746 ↔ P 107511713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 135, value 20. -/
theorem cell5_meet : iter 135 11945746 = iter 135 107511713 := by
  decide +kernel
/-- Cell 6 at j = 324: u = 99 + 324*128 = 41571, B = 23944978, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 23944978 = 1 ∧ iter 112 215504801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23944978 ↔ P 215504801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 159995. -/
theorem cell6_meet : iter 31 23944978 = iter 31 215504801 := by
  decide +kernel
/-- Cell 7 at j = 324: u = 35 + 324*256 = 82979, B = 47795986, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 47795986 = 1 ∧ iter 105 430163873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47795986 ↔ P 430163873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4784996. -/
theorem cell7_meet : iter 16 47795986 = iter 16 430163873 := by
  decide +kernel
/-- Cell 8 at j = 324: u = 419 + 324*512 = 166307, B = 95792914, arrivals 82/152. -/
theorem cell8_arrivals :
    iter 82 95792914 = 1 ∧ iter 152 862136225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95792914 ↔ P 862136225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 95792914 = iter 151 862136225 := by
  decide +kernel
/-- Cell 9 at j = 324: u = 675 + 324*1024 = 332451, B = 191491858, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 191491858 = 1 ∧ iter 191 1723426721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191491858 ↔ P 1723426721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 47. -/
theorem cell9_meet : iter 125 191491858 = iter 125 1723426721 := by
  decide +kernel
/-- Cell 10 at j = 324: u = 163 + 324*2048 = 663715, B = 382299922, arrivals 192/146. -/
theorem cell10_arrivals :
    iter 192 382299922 = 1 ∧ iter 146 3440699297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382299922 ↔ P 3440699297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 382299922 = iter 191 3440699297 := by
  decide +kernel
/-- Cell 11 at j = 324: u = 1187 + 324*4096 = 1328291, B = 765095698, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 765095698 = 1 ∧ iter 147 6885861281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765095698 ↔ P 6885861281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 18176582. -/
theorem cell11_meet : iter 26 765095698 = iter 26 6885861281 := by
  decide +kernel
/-- Cell 12 at j = 324: u = 7331 + 324*8192 = 2661539, B = 1533046546, arrivals 72/118. -/
theorem cell12_arrivals :
    iter 72 1533046546 = 1 ∧ iter 118 13797418913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1533046546 ↔ P 13797418913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 1533046546 = iter 117 13797418913 := by
  decide +kernel
/-- Cell 13 at j = 324: u = 3235 + 324*16384 = 5311651, B = 3059511058, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 3059511058 = 1 ∧ iter 122 27535599521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3059511058 ↔ P 27535599521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 26225957. -/
theorem cell13_meet : iter 56 3059511058 = iter 56 27535599521 := by
  decide +kernel
/-- Cell 14 at j = 324: u = 11427 + 324*32768 = 10628259, B = 6121877266, arrivals 196/120. -/
theorem cell14_arrivals :
    iter 196 6121877266 = 1 ∧ iter 120 55096895393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6121877266 ↔ P 55096895393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 6121877266 = iter 195 55096895393 := by
  decide +kernel
/-- Cell 16 at j = 324: u = 27811 + 324*131072 = 42495139, B = 24477200146, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 24477200146 = 1 ∧ iter 122 220294801313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24477200146 ↔ P 220294801313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 17484761. -/
theorem cell16_meet : iter 58 24477200146 = iter 58 220294801313 := by
  decide +kernel
/-- Cell 17 at j = 324: u = 224419 + 324*262144 = 85159075, B = 49051627282, arrivals 134/264. -/
theorem cell17_arrivals :
    iter 134 49051627282 = 1 ∧ iter 264 441464645537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49051627282 ↔ P 441464645537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 49051627282 = iter 263 441464645537 := by
  decide +kernel
/-- Cell 18 at j = 324: u = 93347 + 324*524288 = 169962659, B = 97898491666, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 97898491666 = 1 ∧ iter 200 881086424993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97898491666 ↔ P 881086424993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 119, value 695. -/
theorem cell18_meet : iter 119 97898491666 = iter 119 881086424993 := by
  decide +kernel
/-- Cell 28 at j = 324: u = 409824419 + 324*452984832 = 147176909987, B = 84773900152594, arrivals 167/297. -/
theorem cell28_arrivals :
    iter 167 84773900152594 = 1 ∧ iter 297 762965101373345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84773900152594 ↔ P 762965101373345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 84773900152594 = iter 296 762965101373345 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 324: [0, 1, 3, 4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 373330 ≠ iter k 3359969 ∧
    iter k 747154 ≠ iter k 6724385 ∧
    iter k 2992402 ≠ iter k 26931617 ∧
    iter k 5982994 ≠ iter k 53846945 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k⟩

end GuardedOutstandingJ324
