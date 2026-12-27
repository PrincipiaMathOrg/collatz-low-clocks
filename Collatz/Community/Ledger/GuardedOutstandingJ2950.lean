set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2950.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2950, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2950 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2950.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2950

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










/-- Cell 0 at j = 2950: u = 0 + 2950*2 = 5900, B = 3398482, arrivals 117/125. -/
theorem cell0_arrivals :
    iter 117 3398482 = 1 ∧ iter 125 30586337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3398482 ↔ P 30586337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3398482 = iter 124 30586337 := by
  decide +kernel
/-- Cell 1 at j = 2950: u = 1 + 2950*4 = 11801, B = 6797458, arrivals 99/118. -/
theorem cell1_arrivals :
    iter 99 6797458 = 1 ∧ iter 118 61177121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6797458 ↔ P 61177121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6797458 ≠ iter k 61177121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2950: u = 7 + 2950*8 = 23607, B = 13597714, arrivals 65/100. -/
theorem cell2_arrivals :
    iter 65 13597714 = 1 ∧ iter 100 122379425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13597714 ↔ P 122379425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13597714 ≠ iter k 122379425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2950: u = 11 + 2950*16 = 47211, B = 27193618, arrivals 101/139. -/
theorem cell3_arrivals :
    iter 101 27193618 = 1 ∧ iter 139 244742561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27193618 ↔ P 244742561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 27193618 = iter 138 244742561 := by
  decide +kernel
/-- Cell 4 at j = 2950: u = 19 + 2950*32 = 94419, B = 54385426, arrivals 140/205. -/
theorem cell4_arrivals :
    iter 140 54385426 = 1 ∧ iter 205 489468833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54385426 ↔ P 489468833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54385426 ≠ iter k 489468833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2950: u = 3 + 2950*64 = 188803, B = 108750610, arrivals 95/103. -/
theorem cell5_arrivals :
    iter 95 108750610 = 1 ∧ iter 103 978755489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108750610 ↔ P 978755489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 2. -/
theorem cell5_meet : iter 102 108750610 = iter 102 978755489 := by
  decide +kernel
/-- Cell 6 at j = 2950: u = 99 + 2950*128 = 377699, B = 217554706, arrivals 69/234. -/
theorem cell6_arrivals :
    iter 69 217554706 = 1 ∧ iter 234 1957992353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217554706 ↔ P 1957992353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 217554706 ≠ iter k 1957992353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2950: u = 35 + 2950*256 = 755235, B = 435015442, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 435015442 = 1 ∧ iter 97 3915138977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435015442 ↔ P 3915138977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 74, value 1154. -/
theorem cell7_meet : iter 74 435015442 = iter 74 3915138977 := by
  decide +kernel
/-- Cell 8 at j = 2950: u = 419 + 2950*512 = 1510819, B = 870231826, arrivals 71/98. -/
theorem cell8_arrivals :
    iter 71 870231826 = 1 ∧ iter 98 7832086433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870231826 ↔ P 7832086433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 870231826 ≠ iter k 7832086433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2950: u = 675 + 2950*1024 = 3021475, B = 1740369682, arrivals 107/118. -/
theorem cell9_arrivals :
    iter 107 1740369682 = 1 ∧ iter 118 15663327137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1740369682 ↔ P 15663327137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1740369682 ≠ iter k 15663327137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2950: u = 163 + 2950*2048 = 6041763, B = 3480055570, arrivals 100/108. -/
theorem cell10_arrivals :
    iter 100 3480055570 = 1 ∧ iter 108 31320500129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3480055570 ↔ P 31320500129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 107, value 2. -/
theorem cell10_meet : iter 107 3480055570 = iter 107 31320500129 := by
  decide +kernel
/-- Cell 11 at j = 2950: u = 1187 + 2950*4096 = 12084387, B = 6960606994, arrivals 258/258. -/
theorem cell11_arrivals :
    iter 258 6960606994 = 1 ∧ iter 258 62645462945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6960606994 ↔ P 62645462945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 4385. -/
theorem cell11_meet : iter 168 6960606994 = iter 168 62645462945 := by
  decide +kernel
/-- Cell 12 at j = 2950: u = 7331 + 2950*8192 = 24173731, B = 13924069138, arrivals 99/240. -/
theorem cell12_arrivals :
    iter 99 13924069138 = 1 ∧ iter 240 125316622241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13924069138 ↔ P 125316622241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13924069138 ≠ iter k 125316622241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2950: u = 3235 + 2950*16384 = 48336035, B = 27841556242, arrivals 157/222. -/
theorem cell13_arrivals :
    iter 157 27841556242 = 1 ∧ iter 222 250574006177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27841556242 ↔ P 250574006177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27841556242 ≠ iter k 250574006177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2950: u = 11427 + 2950*32768 = 96677027, B = 55685967634, arrivals 139/261. -/
theorem cell14_arrivals :
    iter 139 55685967634 = 1 ∧ iter 261 501173708705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55685967634 ↔ P 501173708705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 260, value 2. -/
theorem cell14_meet : iter 260 55685967634 = iter 260 501173708705 := by
  decide +kernel
/-- Cell 16 at j = 2950: u = 27811 + 2950*131072 = 386690211, B = 222733561618, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 222733561618 = 1 ∧ iter 217 2004602054561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222733561618 ↔ P 2004602054561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 60689. -/
theorem cell16_meet : iter 128 222733561618 = iter 128 2004602054561 := by
  decide +kernel
/-- Cell 17 at j = 2950: u = 224419 + 2950*262144 = 773549219, B = 445564350226, arrivals 142/188. -/
theorem cell17_arrivals :
    iter 142 445564350226 = 1 ∧ iter 188 4010079152033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445564350226 ↔ P 4010079152033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 445564350226 = iter 187 4010079152033 := by
  decide +kernel
/-- Cell 18 at j = 2950: u = 93347 + 2950*524288 = 1546742947, B = 890923937554, arrivals 162/143. -/
theorem cell18_arrivals :
    iter 162 890923937554 = 1 ∧ iter 143 8018315437985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890923937554 ↔ P 8018315437985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 890923937554 ≠ iter k 8018315437985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2950: u = 409824419 + 2950*452984832 = 1336715078819, B = 769947885399826, arrivals 289/316. -/
theorem cell28_arrivals :
    iter 289 769947885399826 = 1 ∧ iter 316 6929530968598433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769947885399826 ↔ P 6929530968598433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 769947885399826 ≠ iter k 6929530968598433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2950: [1, 2, 4, 6, 8, 9, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6797458 ≠ iter k 61177121 ∧
    iter k 13597714 ≠ iter k 122379425 ∧
    iter k 54385426 ≠ iter k 489468833 ∧
    iter k 217554706 ≠ iter k 1957992353 ∧
    iter k 870231826 ≠ iter k 7832086433 ∧
    iter k 1740369682 ≠ iter k 15663327137 ∧
    iter k 13924069138 ≠ iter k 125316622241 ∧
    iter k 27841556242 ≠ iter k 250574006177 ∧
    iter k 890923937554 ≠ iter k 8018315437985 ∧
    iter k 769947885399826 ≠ iter k 6929530968598433 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2950
