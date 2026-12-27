set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2344.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2344, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2344 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2344.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2344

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










/-- Cell 0 at j = 2344: u = 0 + 2344*2 = 4688, B = 2700370, arrivals 61/145. -/
theorem cell0_arrivals :
    iter 61 2700370 = 1 ∧ iter 145 24303329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2700370 ↔ P 24303329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2700370 = iter 144 24303329 := by
  decide +kernel
/-- Cell 1 at j = 2344: u = 1 + 2344*4 = 9377, B = 5401234, arrivals 132/78. -/
theorem cell1_arrivals :
    iter 132 5401234 = 1 ∧ iter 78 48611105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5401234 ↔ P 48611105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5401234 = iter 131 48611105 := by
  decide +kernel
/-- Cell 2 at j = 2344: u = 7 + 2344*8 = 18759, B = 10805266, arrivals 68/133. -/
theorem cell2_arrivals :
    iter 68 10805266 = 1 ∧ iter 133 97247393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10805266 ↔ P 97247393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10805266 ≠ iter k 97247393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2344: u = 11 + 2344*16 = 37515, B = 21608722, arrivals 202/202. -/
theorem cell3_arrivals :
    iter 202 21608722 = 1 ∧ iter 202 194478497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21608722 ↔ P 194478497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 2310140. -/
theorem cell3_meet : iter 27 21608722 = iter 27 194478497 := by
  decide +kernel
/-- Cell 4 at j = 2344: u = 19 + 2344*32 = 75027, B = 43215634, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 43215634 = 1 ∧ iter 135 388940705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43215634 ↔ P 388940705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 13860254. -/
theorem cell4_meet : iter 27 43215634 = iter 27 388940705 := by
  decide +kernel
/-- Cell 5 at j = 2344: u = 3 + 2344*64 = 150019, B = 86411026, arrivals 174/101. -/
theorem cell5_arrivals :
    iter 174 86411026 = 1 ∧ iter 101 777699233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86411026 ↔ P 777699233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86411026 ≠ iter k 777699233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2344: u = 99 + 2344*128 = 300131, B = 172875538, arrivals 102/129. -/
theorem cell6_arrivals :
    iter 102 172875538 = 1 ∧ iter 129 1555879841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172875538 ↔ P 1555879841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 172875538 ≠ iter k 1555879841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2344: u = 35 + 2344*256 = 600099, B = 345657106, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 345657106 = 1 ∧ iter 84 3110913953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345657106 ↔ P 3110913953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34604741. -/
theorem cell7_meet : iter 16 345657106 = iter 16 3110913953 := by
  decide +kernel
/-- Cell 8 at j = 2344: u = 419 + 2344*512 = 1200547, B = 691515154, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 691515154 = 1 ∧ iter 131 6223636385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691515154 ↔ P 6223636385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 51922199. -/
theorem cell8_meet : iter 18 691515154 = iter 18 6223636385 := by
  decide +kernel
/-- Cell 9 at j = 2344: u = 675 + 2344*1024 = 2400931, B = 1382936338, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1382936338 = 1 ∧ iter 140 12446427041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1382936338 ↔ P 12446427041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 65709569. -/
theorem cell9_meet : iter 25 1382936338 = iter 25 12446427041 := by
  decide +kernel
/-- Cell 10 at j = 2344: u = 163 + 2344*2048 = 4800675, B = 2765188882, arrivals 106/171. -/
theorem cell10_arrivals :
    iter 106 2765188882 = 1 ∧ iter 171 24886699937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2765188882 ↔ P 24886699937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2765188882 ≠ iter k 24886699937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2344: u = 1187 + 2344*4096 = 9602211, B = 5530873618, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 5530873618 = 1 ∧ iter 104 49777862561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5530873618 ↔ P 49777862561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 21899738. -/
theorem cell11_meet : iter 27 5530873618 = iter 27 49777862561 := by
  decide +kernel
/-- Cell 12 at j = 2344: u = 7331 + 2344*8192 = 19209379, B = 11064602386, arrivals 124/246. -/
theorem cell12_arrivals :
    iter 124 11064602386 = 1 ∧ iter 246 99581421473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11064602386 ↔ P 99581421473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 245, value 2. -/
theorem cell12_meet : iter 245 11064602386 = iter 245 99581421473 := by
  decide +kernel
/-- Cell 13 at j = 2344: u = 3235 + 2344*16384 = 38407331, B = 22122622738, arrivals 247/174. -/
theorem cell13_arrivals :
    iter 247 22122622738 = 1 ∧ iter 174 199103604641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22122622738 ↔ P 199103604641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22122622738 ≠ iter k 199103604641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2344: u = 11427 + 2344*32768 = 76819619, B = 44248100626, arrivals 210/175. -/
theorem cell14_arrivals :
    iter 210 44248100626 = 1 ∧ iter 175 398232905633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44248100626 ↔ P 398232905633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44248100626 ≠ iter k 398232905633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2344: u = 27811 + 2344*131072 = 307260579, B = 176982093586, arrivals 147/212. -/
theorem cell16_arrivals :
    iter 147 176982093586 = 1 ∧ iter 212 1592838842273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176982093586 ↔ P 1592838842273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 176982093586 ≠ iter k 1592838842273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2344: u = 224419 + 2344*262144 = 614689955, B = 354061414162, arrivals 213/232. -/
theorem cell17_arrivals :
    iter 213 354061414162 = 1 ∧ iter 232 3186552727457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354061414162 ↔ P 3186552727457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 354061414162 ≠ iter k 3186552727457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2344: u = 93347 + 2344*524288 = 1229024419, B = 707918065426, arrivals 149/130. -/
theorem cell18_arrivals :
    iter 149 707918065426 = 1 ∧ iter 130 6371262588833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707918065426 ↔ P 6371262588833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 707918065426 ≠ iter k 6371262588833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2344: u = 409824419 + 2344*452984832 = 1062206270627, B = 611830811881234, arrivals 257/257. -/
theorem cell28_arrivals :
    iter 257 611830811881234 = 1 ∧ iter 257 5506477306931105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611830811881234 ↔ P 5506477306931105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 287443729667. -/
theorem cell28_meet : iter 38 611830811881234 = iter 38 5506477306931105 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2344: [2, 5, 6, 10, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10805266 ≠ iter k 97247393 ∧
    iter k 86411026 ≠ iter k 777699233 ∧
    iter k 172875538 ≠ iter k 1555879841 ∧
    iter k 2765188882 ≠ iter k 24886699937 ∧
    iter k 22122622738 ≠ iter k 199103604641 ∧
    iter k 44248100626 ≠ iter k 398232905633 ∧
    iter k 176982093586 ≠ iter k 1592838842273 ∧
    iter k 354061414162 ≠ iter k 3186552727457 ∧
    iter k 707918065426 ≠ iter k 6371262588833 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2344
