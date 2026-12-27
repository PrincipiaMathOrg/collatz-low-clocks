set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2088.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2088, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2088 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2088.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2088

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










/-- Cell 0 at j = 2088: u = 0 + 2088*2 = 4176, B = 2405458, arrivals 153/164. -/
theorem cell0_arrivals :
    iter 153 2405458 = 1 ∧ iter 164 21649121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2405458 ↔ P 21649121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2405458 ≠ iter k 21649121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2088: u = 1 + 2088*4 = 8353, B = 4811410, arrivals 154/116. -/
theorem cell1_arrivals :
    iter 154 4811410 = 1 ∧ iter 116 43302689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4811410 ↔ P 43302689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4811410 = iter 153 43302689 := by
  decide +kernel
/-- Cell 2 at j = 2088: u = 7 + 2088*8 = 16711, B = 9625618, arrivals 82/163. -/
theorem cell2_arrivals :
    iter 82 9625618 = 1 ∧ iter 163 86630561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9625618 ↔ P 86630561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9625618 ≠ iter k 86630561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2088: u = 11 + 2088*16 = 33419, B = 19249426, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 19249426 = 1 ∧ iter 118 173244833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19249426 ↔ P 173244833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 524. -/
theorem cell3_meet : iter 96 19249426 = iter 96 173244833 := by
  decide +kernel
/-- Cell 4 at j = 2088: u = 19 + 2088*32 = 66835, B = 38497042, arrivals 92/68. -/
theorem cell4_arrivals :
    iter 92 38497042 = 1 ∧ iter 68 346473377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38497042 ↔ P 346473377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 38497042 = iter 91 346473377 := by
  decide +kernel
/-- Cell 5 at j = 2088: u = 3 + 2088*64 = 133635, B = 76973842, arrivals 120/196. -/
theorem cell5_arrivals :
    iter 120 76973842 = 1 ∧ iter 196 692764577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76973842 ↔ P 692764577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 76973842 = iter 195 692764577 := by
  decide +kernel
/-- Cell 6 at j = 2088: u = 99 + 2088*128 = 267363, B = 154001170, arrivals 121/197. -/
theorem cell6_arrivals :
    iter 121 154001170 = 1 ∧ iter 197 1386010529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154001170 ↔ P 1386010529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 154001170 = iter 196 1386010529 := by
  decide +kernel
/-- Cell 7 at j = 2088: u = 35 + 2088*256 = 534563, B = 307908370, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 307908370 = 1 ∧ iter 87 2771175329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307908370 ↔ P 2771175329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30825605. -/
theorem cell7_meet : iter 16 307908370 = iter 16 2771175329 := by
  decide +kernel
/-- Cell 8 at j = 2088: u = 419 + 2088*512 = 1069475, B = 616017682, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 616017682 = 1 ∧ iter 123 5544159137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616017682 ↔ P 5544159137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 46253495. -/
theorem cell8_meet : iter 18 616017682 = iter 18 5544159137 := by
  decide +kernel
/-- Cell 9 at j = 2088: u = 675 + 2088*1024 = 2138787, B = 1231941394, arrivals 124/97. -/
theorem cell9_arrivals :
    iter 124 1231941394 = 1 ∧ iter 97 11087472545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231941394 ↔ P 11087472545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1231941394 ≠ iter k 11087472545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2088: u = 163 + 2088*2048 = 4276387, B = 2463198994, arrivals 163/201. -/
theorem cell10_arrivals :
    iter 163 2463198994 = 1 ∧ iter 201 22168790945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2463198994 ↔ P 22168790945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 2463198994 = iter 200 22168790945 := by
  decide +kernel
/-- Cell 11 at j = 2088: u = 1187 + 2088*4096 = 8553635, B = 4926893842, arrivals 202/107. -/
theorem cell11_arrivals :
    iter 202 4926893842 = 1 ∧ iter 107 44342044577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4926893842 ↔ P 44342044577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4926893842 ≠ iter k 44342044577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2088: u = 7331 + 2088*8192 = 17112227, B = 9856642834, arrivals 92/184. -/
theorem cell12_arrivals :
    iter 92 9856642834 = 1 ∧ iter 184 88709785505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9856642834 ↔ P 88709785505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9856642834 = iter 183 88709785505 := by
  decide +kernel
/-- Cell 13 at j = 2088: u = 3235 + 2088*16384 = 34213027, B = 19706703634, arrivals 204/204. -/
theorem cell13_arrivals :
    iter 204 19706703634 = 1 ∧ iter 204 177360332705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19706703634 ↔ P 177360332705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 469766. -/
theorem cell13_meet : iter 74 19706703634 = iter 74 177360332705 := by
  decide +kernel
/-- Cell 14 at j = 2088: u = 11427 + 2088*32768 = 68431011, B = 39416262418, arrivals 129/78. -/
theorem cell14_arrivals :
    iter 129 39416262418 = 1 ∧ iter 78 354746361761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39416262418 ↔ P 354746361761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39416262418 ≠ iter k 354746361761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2088: u = 27811 + 2088*131072 = 273706147, B = 157654740754, arrivals 96/96. -/
theorem cell16_arrivals :
    iter 96 157654740754 = 1 ∧ iter 96 1418892666785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157654740754 ↔ P 1418892666785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 1564130. -/
theorem cell16_meet : iter 61 157654740754 = iter 61 1418892666785 := by
  decide +kernel
/-- Cell 17 at j = 2088: u = 224419 + 2088*262144 = 547581091, B = 315406708498, arrivals 216/132. -/
theorem cell17_arrivals :
    iter 216 315406708498 = 1 ∧ iter 132 2838660376481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315406708498 ↔ P 2838660376481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 315406708498 = iter 215 2838660376481 := by
  decide +kernel
/-- Cell 18 at j = 2088: u = 93347 + 2088*524288 = 1094806691, B = 630608654098, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 630608654098 = 1 ∧ iter 209 5675477886881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630608654098 ↔ P 5675477886881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 586541. -/
theorem cell18_meet : iter 66 630608654098 = iter 66 5675477886881 := by
  decide +kernel
/-- Cell 28 at j = 2088: u = 409824419 + 2088*452984832 = 946242153635, B = 545035480493842, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 545035480493842 = 1 ∧ iter 222 4905319324444577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545035480493842 ↔ P 4905319324444577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 256062670058. -/
theorem cell28_meet : iter 38 545035480493842 = iter 38 4905319324444577 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2088: [0, 2, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2405458 ≠ iter k 21649121 ∧
    iter k 9625618 ≠ iter k 86630561 ∧
    iter k 1231941394 ≠ iter k 11087472545 ∧
    iter k 4926893842 ≠ iter k 44342044577 ∧
    iter k 39416262418 ≠ iter k 354746361761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2088
