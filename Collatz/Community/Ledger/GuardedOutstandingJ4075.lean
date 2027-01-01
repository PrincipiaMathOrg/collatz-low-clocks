set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4075.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4075, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4075 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4075.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4075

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










/-- Cell 0 at j = 4075: u = 0 + 4075*2 = 8150, B = 4694482, arrivals 73/154. -/
theorem cell0_arrivals :
    iter 73 4694482 = 1 ∧ iter 154 42250337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4694482 ↔ P 42250337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4694482 ≠ iter k 42250337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4075: u = 1 + 4075*4 = 16301, B = 9389458, arrivals 90/71. -/
theorem cell1_arrivals :
    iter 90 9389458 = 1 ∧ iter 71 84505121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9389458 ↔ P 84505121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9389458 ≠ iter k 84505121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4075: u = 7 + 4075*8 = 32607, B = 18781714, arrivals 129/202. -/
theorem cell2_arrivals :
    iter 129 18781714 = 1 ∧ iter 202 169035425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18781714 ↔ P 169035425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18781714 ≠ iter k 169035425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4075: u = 11 + 4075*16 = 65211, B = 37561618, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 37561618 = 1 ∧ iter 92 338054561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37561618 ↔ P 338054561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 564698. -/
theorem cell3_meet : iter 33 37561618 = iter 33 338054561 := by
  decide +kernel
/-- Cell 4 at j = 4075: u = 19 + 4075*32 = 130419, B = 75121426, arrivals 74/77. -/
theorem cell4_arrivals :
    iter 74 75121426 = 1 ∧ iter 77 676092833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75121426 ↔ P 676092833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75121426 ≠ iter k 676092833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4075: u = 3 + 4075*64 = 260803, B = 150222610, arrivals 159/113. -/
theorem cell5_arrivals :
    iter 159 150222610 = 1 ∧ iter 113 1352003489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150222610 ↔ P 1352003489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 150222610 = iter 158 1352003489 := by
  decide +kernel
/-- Cell 6 at j = 4075: u = 99 + 4075*128 = 521699, B = 300498706, arrivals 141/133. -/
theorem cell6_arrivals :
    iter 141 300498706 = 1 ∧ iter 133 2704488353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300498706 ↔ P 2704488353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 300498706 = iter 140 2704488353 := by
  decide +kernel
/-- Cell 7 at j = 4075: u = 35 + 4075*256 = 1043235, B = 600903442, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 600903442 = 1 ∧ iter 180 5408130977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600903442 ↔ P 5408130977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 304550867. -/
theorem cell7_meet : iter 20 600903442 = iter 20 5408130977 := by
  decide +kernel
/-- Cell 8 at j = 4075: u = 419 + 4075*512 = 2086819, B = 1202007826, arrivals 219/143. -/
theorem cell8_arrivals :
    iter 219 1202007826 = 1 ∧ iter 143 10818070433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202007826 ↔ P 10818070433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1202007826 = iter 218 10818070433 := by
  decide +kernel
/-- Cell 9 at j = 4075: u = 675 + 4075*1024 = 4173475, B = 2403921682, arrivals 98/220. -/
theorem cell9_arrivals :
    iter 98 2403921682 = 1 ∧ iter 220 21635295137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2403921682 ↔ P 21635295137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 2403921682 = iter 219 21635295137 := by
  decide +kernel
/-- Cell 10 at j = 4075: u = 163 + 4075*2048 = 8345763, B = 4807159570, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 4807159570 = 1 ∧ iter 164 43264436129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4807159570 ↔ P 43264436129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 5447. -/
theorem cell10_meet : iter 99 4807159570 = iter 99 43264436129 := by
  decide +kernel
/-- Cell 11 at j = 4075: u = 1187 + 4075*4096 = 16692387, B = 9614814994, arrivals 195/203. -/
theorem cell11_arrivals :
    iter 195 9614814994 = 1 ∧ iter 203 86533334945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9614814994 ↔ P 86533334945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9614814994 = iter 202 86533334945 := by
  decide +kernel
/-- Cell 12 at j = 4075: u = 7331 + 4075*8192 = 33389731, B = 19232485138, arrivals 223/166. -/
theorem cell12_arrivals :
    iter 223 19232485138 = 1 ∧ iter 166 173092366241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19232485138 ↔ P 173092366241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19232485138 ≠ iter k 173092366241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4075: u = 3235 + 4075*16384 = 66768035, B = 38458388242, arrivals 121/167. -/
theorem cell13_arrivals :
    iter 121 38458388242 = 1 ∧ iter 167 346125494177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38458388242 ↔ P 346125494177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 38458388242 = iter 166 346125494177 := by
  decide +kernel
/-- Cell 14 at j = 4075: u = 11427 + 4075*32768 = 133541027, B = 76919631634, arrivals 206/168. -/
theorem cell14_arrivals :
    iter 206 76919631634 = 1 ∧ iter 168 692276684705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76919631634 ↔ P 692276684705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 76919631634 = iter 205 692276684705 := by
  decide +kernel
/-- Cell 16 at j = 4075: u = 27811 + 4075*131072 = 534146211, B = 307668217618, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 307668217618 = 1 ∧ iter 124 2769013958561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307668217618 ↔ P 2769013958561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 1808858. -/
theorem cell16_meet : iter 57 307668217618 = iter 57 2769013958561 := by
  decide +kernel
/-- Cell 17 at j = 4075: u = 224419 + 4075*262144 = 1068461219, B = 615433662226, arrivals 171/228. -/
theorem cell17_arrivals :
    iter 171 615433662226 = 1 ∧ iter 228 5538902960033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615433662226 ↔ P 5538902960033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 615433662226 ≠ iter k 5538902960033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4075: u = 93347 + 4075*524288 = 2136566947, B = 1230662561554, arrivals 126/191. -/
theorem cell18_arrivals :
    iter 126 1230662561554 = 1 ∧ iter 191 11075963053985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230662561554 ↔ P 11075963053985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1230662561554 ≠ iter k 11075963053985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4075: u = 409824419 + 4075*452984832 = 1846323014819, B = 1063482056535826, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 1063482056535826 = 1 ∧ iter 196 9571338508822433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063482056535826 ↔ P 9571338508822433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 3956642678. -/
theorem cell28_meet : iter 64 1063482056535826 = iter 64 9571338508822433 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4075: [0, 1, 2, 4, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4694482 ≠ iter k 42250337 ∧
    iter k 9389458 ≠ iter k 84505121 ∧
    iter k 18781714 ≠ iter k 169035425 ∧
    iter k 75121426 ≠ iter k 676092833 ∧
    iter k 19232485138 ≠ iter k 173092366241 ∧
    iter k 615433662226 ≠ iter k 5538902960033 ∧
    iter k 1230662561554 ≠ iter k 11075963053985 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4075
