set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1088.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1088, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1088 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1088.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1088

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










/-- Cell 0 at j = 1088: u = 0 + 1088*2 = 2176, B = 1253458, arrivals 141/122. -/
theorem cell0_arrivals :
    iter 141 1253458 = 1 ∧ iter 122 11281121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253458 ↔ P 11281121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1253458 ≠ iter k 11281121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1088: u = 1 + 1088*4 = 4353, B = 2507410, arrivals 134/199. -/
theorem cell1_arrivals :
    iter 134 2507410 = 1 ∧ iter 199 22566689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2507410 ↔ P 22566689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2507410 ≠ iter k 22566689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1088: u = 7 + 1088*8 = 8711, B = 5017618, arrivals 135/181. -/
theorem cell2_arrivals :
    iter 135 5017618 = 1 ∧ iter 181 45158561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5017618 ↔ P 45158561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 5017618 = iter 180 45158561 := by
  decide +kernel
/-- Cell 3 at j = 1088: u = 11 + 1088*16 = 17419, B = 10033426, arrivals 182/182. -/
theorem cell3_arrivals :
    iter 182 10033426 = 1 ∧ iter 182 90300833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10033426 ↔ P 90300833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 181217. -/
theorem cell3_meet : iter 47 10033426 = iter 47 90300833 := by
  decide +kernel
/-- Cell 4 at j = 1088: u = 19 + 1088*32 = 34835, B = 20065042, arrivals 80/183. -/
theorem cell4_arrivals :
    iter 80 20065042 = 1 ∧ iter 183 180585377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20065042 ↔ P 180585377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20065042 ≠ iter k 180585377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1088: u = 3 + 1088*64 = 69635, B = 40109842, arrivals 65/65. -/
theorem cell5_arrivals :
    iter 65 40109842 = 1 ∧ iter 65 360988577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40109842 ↔ P 360988577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 4517453. -/
theorem cell5_meet : iter 19 40109842 = iter 19 360988577 := by
  decide +kernel
/-- Cell 6 at j = 1088: u = 99 + 1088*128 = 139363, B = 80273170, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 80273170 = 1 ∧ iter 128 722458529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80273170 ↔ P 722458529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 767. -/
theorem cell6_meet : iter 88 80273170 = iter 88 722458529 := by
  decide +kernel
/-- Cell 7 at j = 1088: u = 35 + 1088*256 = 278563, B = 160452370, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 160452370 = 1 ∧ iter 113 1444071329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160452370 ↔ P 1444071329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16063355. -/
theorem cell7_meet : iter 16 160452370 = iter 16 1444071329 := by
  decide +kernel
/-- Cell 8 at j = 1088: u = 419 + 1088*512 = 557475, B = 321105682, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 321105682 = 1 ∧ iter 84 2889951137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321105682 ↔ P 2889951137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 24110120. -/
theorem cell8_meet : iter 18 321105682 = iter 18 2889951137 := by
  decide +kernel
/-- Cell 9 at j = 1088: u = 675 + 1088*1024 = 1114787, B = 642117394, arrivals 112/207. -/
theorem cell9_arrivals :
    iter 112 642117394 = 1 ∧ iter 207 5779056545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642117394 ↔ P 5779056545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 642117394 ≠ iter k 5779056545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1088: u = 163 + 1088*2048 = 2228387, B = 1283550994, arrivals 86/189. -/
theorem cell10_arrivals :
    iter 86 1283550994 = 1 ∧ iter 189 11551958945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1283550994 ↔ P 11551958945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1283550994 ≠ iter k 11551958945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1088: u = 1187 + 1088*4096 = 4457635, B = 2567597842, arrivals 144/209. -/
theorem cell11_arrivals :
    iter 144 2567597842 = 1 ∧ iter 209 23108380577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2567597842 ↔ P 23108380577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2567597842 ≠ iter k 23108380577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1088: u = 7331 + 1088*8192 = 8920227, B = 5138050834, arrivals 191/191. -/
theorem cell12_arrivals :
    iter 191 5138050834 = 1 ∧ iter 191 46242457505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5138050834 ↔ P 46242457505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 47. -/
theorem cell12_meet : iter 125 5138050834 = iter 125 46242457505 := by
  decide +kernel
/-- Cell 13 at j = 1088: u = 3235 + 1088*16384 = 17829027, B = 10269519634, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 10269519634 = 1 ∧ iter 135 92425676705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10269519634 ↔ P 92425676705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 53669. -/
theorem cell13_meet : iter 54 10269519634 = iter 54 92425676705 := by
  decide +kernel
/-- Cell 14 at j = 1088: u = 11427 + 1088*32768 = 35663011, B = 20541894418, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 20541894418 = 1 ∧ iter 174 184877049761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20541894418 ↔ P 184877049761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 1262. -/
theorem cell14_meet : iter 146 20541894418 = iter 146 184877049761 := by
  decide +kernel
/-- Cell 16 at j = 1088: u = 27811 + 1088*131072 = 142634147, B = 82157268754, arrivals 214/176. -/
theorem cell16_arrivals :
    iter 214 82157268754 = 1 ∧ iter 176 739415418785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82157268754 ↔ P 739415418785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 82157268754 = iter 213 739415418785 := by
  decide +kernel
/-- Cell 17 at j = 1088: u = 224419 + 1088*262144 = 285437091, B = 164411764498, arrivals 188/180. -/
theorem cell17_arrivals :
    iter 188 164411764498 = 1 ∧ iter 180 1479705880481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164411764498 ↔ P 1479705880481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 164411764498 = iter 187 1479705880481 := by
  decide +kernel
/-- Cell 18 at j = 1088: u = 93347 + 1088*524288 = 570518691, B = 328618766098, arrivals 281/300. -/
theorem cell18_arrivals :
    iter 281 328618766098 = 1 ∧ iter 300 2957568894881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328618766098 ↔ P 2957568894881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 328618766098 ≠ iter k 2957568894881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1088: u = 409824419 + 1088*452984832 = 493257321635, B = 284116217261842, arrivals 145/183. -/
theorem cell28_arrivals :
    iter 145 284116217261842 = 1 ∧ iter 183 2557045955356577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284116217261842 ↔ P 2557045955356577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 284116217261842 = iter 182 2557045955356577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1088: [0, 1, 4, 9, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1253458 ≠ iter k 11281121 ∧
    iter k 2507410 ≠ iter k 22566689 ∧
    iter k 20065042 ≠ iter k 180585377 ∧
    iter k 642117394 ≠ iter k 5779056545 ∧
    iter k 1283550994 ≠ iter k 11551958945 ∧
    iter k 2567597842 ≠ iter k 23108380577 ∧
    iter k 328618766098 ≠ iter k 2957568894881 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1088
