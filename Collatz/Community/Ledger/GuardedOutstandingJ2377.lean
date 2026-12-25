set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2377.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2377, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2377 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2377.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2377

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










/-- Cell 0 at j = 2377: u = 0 + 2377*2 = 4754, B = 2738386, arrivals 74/150. -/
theorem cell0_arrivals :
    iter 74 2738386 = 1 ∧ iter 150 24645473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2738386 ↔ P 24645473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2738386 = iter 149 24645473 := by
  decide +kernel
/-- Cell 1 at j = 2377: u = 1 + 2377*4 = 9509, B = 5477266, arrivals 151/151. -/
theorem cell1_arrivals :
    iter 151 5477266 = 1 ∧ iter 151 49295393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5477266 ↔ P 49295393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 375617. -/
theorem cell1_meet : iter 53 5477266 = iter 53 49295393 := by
  decide +kernel
/-- Cell 2 at j = 2377: u = 7 + 2377*8 = 19023, B = 10957330, arrivals 76/114. -/
theorem cell2_arrivals :
    iter 76 10957330 = 1 ∧ iter 114 98615969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10957330 ↔ P 98615969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 10957330 = iter 113 98615969 := by
  decide +kernel
/-- Cell 3 at j = 2377: u = 11 + 2377*16 = 38043, B = 21912850, arrivals 134/145. -/
theorem cell3_arrivals :
    iter 134 21912850 = 1 ∧ iter 145 197215649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21912850 ↔ P 197215649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21912850 ≠ iter k 197215649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2377: u = 19 + 2377*32 = 76083, B = 43823890, arrivals 97/116. -/
theorem cell4_arrivals :
    iter 97 43823890 = 1 ∧ iter 116 394415009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43823890 ↔ P 394415009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43823890 ≠ iter k 394415009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2377: u = 3 + 2377*64 = 152131, B = 87627538, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 87627538 = 1 ∧ iter 155 788647841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87627538 ↔ P 788647841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 33308651. -/
theorem cell5_meet : iter 22 87627538 = iter 22 788647841 := by
  decide +kernel
/-- Cell 6 at j = 2377: u = 99 + 2377*128 = 304355, B = 175308562, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 175308562 = 1 ∧ iter 99 1577777057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175308562 ↔ P 1577777057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 29616725. -/
theorem cell6_meet : iter 20 175308562 = iter 20 1577777057 := by
  decide +kernel
/-- Cell 7 at j = 2377: u = 35 + 2377*256 = 608547, B = 350523154, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 350523154 = 1 ∧ iter 133 3154708385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350523154 ↔ P 3154708385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 52637843. -/
theorem cell7_meet : iter 17 350523154 = iter 17 3154708385 := by
  decide +kernel
/-- Cell 8 at j = 2377: u = 419 + 2377*512 = 1217443, B = 701247250, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 701247250 = 1 ∧ iter 120 6311225249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701247250 ↔ P 6311225249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 39489698. -/
theorem cell8_meet : iter 20 701247250 = iter 20 6311225249 := by
  decide +kernel
/-- Cell 9 at j = 2377: u = 675 + 2377*1024 = 2434723, B = 1402400530, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1402400530 = 1 ∧ iter 121 12621604769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1402400530 ↔ P 12621604769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 39487052. -/
theorem cell9_meet : iter 21 1402400530 = iter 21 12621604769 := by
  decide +kernel
/-- Cell 10 at j = 2377: u = 163 + 2377*2048 = 4868259, B = 2804117266, arrivals 160/160. -/
theorem cell10_arrivals :
    iter 160 2804117266 = 1 ∧ iter 160 25237055393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2804117266 ↔ P 25237055393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 47. -/
theorem cell10_meet : iter 94 2804117266 = iter 94 25237055393 := by
  decide +kernel
/-- Cell 11 at j = 2377: u = 1187 + 2377*4096 = 9737379, B = 5608730386, arrivals 169/161. -/
theorem cell11_arrivals :
    iter 169 5608730386 = 1 ∧ iter 161 50478573473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5608730386 ↔ P 50478573473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5608730386 = iter 168 50478573473 := by
  decide +kernel
/-- Cell 12 at j = 2377: u = 7331 + 2377*8192 = 19479715, B = 11220315922, arrivals 124/154. -/
theorem cell12_arrivals :
    iter 124 11220315922 = 1 ∧ iter 154 100982843297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11220315922 ↔ P 100982843297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 11220315922 = iter 153 100982843297 := by
  decide +kernel
/-- Cell 13 at j = 2377: u = 3235 + 2377*16384 = 38948003, B = 22434049810, arrivals 139/155. -/
theorem cell13_arrivals :
    iter 139 22434049810 = 1 ∧ iter 155 201906448289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22434049810 ↔ P 201906448289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 22434049810 = iter 154 201906448289 := by
  decide +kernel
/-- Cell 14 at j = 2377: u = 11427 + 2377*32768 = 77900963, B = 44870954770, arrivals 229/172. -/
theorem cell14_arrivals :
    iter 229 44870954770 = 1 ∧ iter 172 403838592929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44870954770 ↔ P 403838592929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44870954770 ≠ iter k 403838592929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2377: u = 27811 + 2377*131072 = 311585955, B = 179473510162, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 179473510162 = 1 ∧ iter 166 1615261591457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179473510162 ↔ P 1615261591457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 100, value 47. -/
theorem cell16_meet : iter 100 179473510162 = iter 100 1615261591457 := by
  decide +kernel
/-- Cell 17 at j = 2377: u = 224419 + 2377*262144 = 623340707, B = 359044247314, arrivals 129/175. -/
theorem cell17_arrivals :
    iter 129 359044247314 = 1 ∧ iter 175 3231398225825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359044247314 ↔ P 3231398225825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 359044247314 = iter 174 3231398225825 := by
  decide +kernel
/-- Cell 18 at j = 2377: u = 93347 + 2377*524288 = 1246325923, B = 717883731730, arrivals 279/144. -/
theorem cell18_arrivals :
    iter 279 717883731730 = 1 ∧ iter 144 6460953585569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717883731730 ↔ P 6460953585569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 717883731730 ≠ iter k 6460953585569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2377: u = 409824419 + 2377*452984832 = 1077154770083, B = 620441147567890, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 620441147567890 = 1 ∧ iter 200 5583970328111009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620441147567890 ↔ P 5583970328111009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 1329596123537. -/
theorem cell28_meet : iter 58 620441147567890 = iter 58 5583970328111009 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2377: [3, 4, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21912850 ≠ iter k 197215649 ∧
    iter k 43823890 ≠ iter k 394415009 ∧
    iter k 44870954770 ≠ iter k 403838592929 ∧
    iter k 717883731730 ≠ iter k 6460953585569 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2377
