set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3990.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3990, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3990 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3990.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3990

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










/-- Cell 0 at j = 3990: u = 0 + 3990*2 = 7980, B = 4596562, arrivals 119/165. -/
theorem cell0_arrivals :
    iter 119 4596562 = 1 ∧ iter 165 41369057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4596562 ↔ P 41369057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4596562 = iter 164 41369057 := by
  decide +kernel
/-- Cell 1 at j = 3990: u = 1 + 3990*4 = 15961, B = 9193618, arrivals 109/147. -/
theorem cell1_arrivals :
    iter 109 9193618 = 1 ∧ iter 147 82742561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9193618 ↔ P 82742561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9193618 = iter 146 82742561 := by
  decide +kernel
/-- Cell 2 at j = 3990: u = 7 + 3990*8 = 31927, B = 18390034, arrivals 186/140. -/
theorem cell2_arrivals :
    iter 186 18390034 = 1 ∧ iter 140 165510305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18390034 ↔ P 165510305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 18390034 = iter 185 165510305 := by
  decide +kernel
/-- Cell 3 at j = 3990: u = 11 + 3990*16 = 63851, B = 36778258, arrivals 149/130. -/
theorem cell3_arrivals :
    iter 149 36778258 = 1 ∧ iter 130 331004321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36778258 ↔ P 331004321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36778258 ≠ iter k 331004321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3990: u = 19 + 3990*32 = 127699, B = 73554706, arrivals 196/150. -/
theorem cell4_arrivals :
    iter 196 73554706 = 1 ∧ iter 150 661992353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73554706 ↔ P 661992353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 73554706 = iter 195 661992353 := by
  decide +kernel
/-- Cell 5 at j = 3990: u = 3 + 3990*64 = 255363, B = 147089170, arrivals 170/113. -/
theorem cell5_arrivals :
    iter 170 147089170 = 1 ∧ iter 113 1323802529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147089170 ↔ P 1323802529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147089170 ≠ iter k 1323802529 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3990: u = 99 + 3990*128 = 510819, B = 294231826, arrivals 144/114. -/
theorem cell6_arrivals :
    iter 144 294231826 = 1 ∧ iter 114 2648086433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294231826 ↔ P 2648086433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 294231826 = iter 143 2648086433 := by
  decide +kernel
/-- Cell 7 at j = 3990: u = 35 + 3990*256 = 1021475, B = 588369682, arrivals 145/126. -/
theorem cell7_arrivals :
    iter 145 588369682 = 1 ∧ iter 126 5295327137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588369682 ↔ P 5295327137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 588369682 ≠ iter k 5295327137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3990: u = 419 + 3990*512 = 2043299, B = 1176940306, arrivals 219/146. -/
theorem cell8_arrivals :
    iter 219 1176940306 = 1 ∧ iter 146 10592462753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176940306 ↔ P 10592462753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1176940306 ≠ iter k 10592462753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3990: u = 675 + 3990*1024 = 4086435, B = 2353786642, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2353786642 = 1 ∧ iter 136 21184079777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2353786642 ↔ P 21184079777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 9447077. -/
theorem cell9_meet : iter 46 2353786642 = iter 46 21184079777 := by
  decide +kernel
/-- Cell 10 at j = 3990: u = 163 + 3990*2048 = 8171683, B = 4706889490, arrivals 129/175. -/
theorem cell10_arrivals :
    iter 129 4706889490 = 1 ∧ iter 175 42362005409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4706889490 ↔ P 42362005409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4706889490 = iter 174 42362005409 := by
  decide +kernel
/-- Cell 11 at j = 3990: u = 1187 + 3990*4096 = 16344227, B = 9414274834, arrivals 287/222. -/
theorem cell11_arrivals :
    iter 287 9414274834 = 1 ∧ iter 222 84728473505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9414274834 ↔ P 84728473505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9414274834 ≠ iter k 84728473505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3990: u = 7331 + 3990*8192 = 32693411, B = 18831404818, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 18831404818 = 1 ∧ iter 150 169482643361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18831404818 ↔ P 169482643361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 104, value 668. -/
theorem cell12_meet : iter 104 18831404818 = iter 104 169482643361 := by
  decide +kernel
/-- Cell 13 at j = 3990: u = 3235 + 3990*16384 = 65375395, B = 37656227602, arrivals 243/224. -/
theorem cell13_arrivals :
    iter 243 37656227602 = 1 ∧ iter 224 338906048417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37656227602 ↔ P 338906048417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37656227602 ≠ iter k 338906048417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3990: u = 11427 + 3990*32768 = 130755747, B = 75315310354, arrivals 122/225. -/
theorem cell14_arrivals :
    iter 122 75315310354 = 1 ∧ iter 225 677837793185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75315310354 ↔ P 677837793185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75315310354 ≠ iter k 677837793185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3990: u = 27811 + 3990*131072 = 523005091, B = 301250932498, arrivals 227/254. -/
theorem cell16_arrivals :
    iter 227 301250932498 = 1 ∧ iter 254 2711258392481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301250932498 ↔ P 2711258392481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 301250932498 ≠ iter k 2711258392481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3990: u = 224419 + 3990*262144 = 1046178979, B = 602599091986, arrivals 125/171. -/
theorem cell17_arrivals :
    iter 125 602599091986 = 1 ∧ iter 171 5423391827873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602599091986 ↔ P 5423391827873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 602599091986 = iter 170 5423391827873 := by
  decide +kernel
/-- Cell 18 at j = 3990: u = 93347 + 3990*524288 = 2092002467, B = 1204993421074, arrivals 210/248. -/
theorem cell18_arrivals :
    iter 210 1204993421074 = 1 ∧ iter 248 10844940789665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204993421074 ↔ P 10844940789665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1204993421074 = iter 247 10844940789665 := by
  decide +kernel
/-- Cell 28 at j = 3990: u = 409824419 + 3990*452984832 = 1807819304099, B = 1041303919161106, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 1041303919161106 = 1 ∧ iter 261 9371735272449953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041303919161106 ↔ P 9371735272449953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 41324051198. -/
theorem cell28_meet : iter 59 1041303919161106 = iter 59 9371735272449953 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3990: [3, 5, 7, 8, 11, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36778258 ≠ iter k 331004321 ∧
    iter k 147089170 ≠ iter k 1323802529 ∧
    iter k 588369682 ≠ iter k 5295327137 ∧
    iter k 1176940306 ≠ iter k 10592462753 ∧
    iter k 9414274834 ≠ iter k 84728473505 ∧
    iter k 37656227602 ≠ iter k 338906048417 ∧
    iter k 75315310354 ≠ iter k 677837793185 ∧
    iter k 301250932498 ≠ iter k 2711258392481 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3990
