set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3128.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3128, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3128 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3128.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3128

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










/-- Cell 0 at j = 3128: u = 0 + 3128*2 = 6256, B = 3603538, arrivals 133/95. -/
theorem cell0_arrivals :
    iter 133 3603538 = 1 ∧ iter 95 32431841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3603538 ↔ P 32431841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3603538 = iter 132 32431841 := by
  decide +kernel
/-- Cell 1 at j = 3128: u = 1 + 3128*4 = 12513, B = 7207570, arrivals 164/153. -/
theorem cell1_arrivals :
    iter 164 7207570 = 1 ∧ iter 153 64868129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7207570 ↔ P 64868129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7207570 ≠ iter k 64868129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3128: u = 7 + 3128*8 = 25031, B = 14417938, arrivals 65/100. -/
theorem cell2_arrivals :
    iter 65 14417938 = 1 ∧ iter 100 129761441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14417938 ↔ P 129761441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14417938 ≠ iter k 129761441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3128: u = 11 + 3128*16 = 50059, B = 28834066, arrivals 66/166. -/
theorem cell3_arrivals :
    iter 66 28834066 = 1 ∧ iter 166 259506593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28834066 ↔ P 259506593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 28834066 = iter 165 259506593 := by
  decide +kernel
/-- Cell 4 at j = 3128: u = 19 + 3128*32 = 100115, B = 57666322, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 57666322 = 1 ∧ iter 167 518996897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57666322 ↔ P 518996897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 31745. -/
theorem cell4_meet : iter 98 57666322 = iter 98 518996897 := by
  decide +kernel
/-- Cell 5 at j = 3128: u = 3 + 3128*64 = 200195, B = 115312402, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 115312402 = 1 ∧ iter 157 1037811617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115312402 ↔ P 1037811617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 115312402 = iter 156 1037811617 := by
  decide +kernel
/-- Cell 6 at j = 3128: u = 99 + 3128*128 = 400483, B = 230678290, arrivals 158/139. -/
theorem cell6_arrivals :
    iter 158 230678290 = 1 ∧ iter 139 2076104609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230678290 ↔ P 2076104609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 230678290 ≠ iter k 2076104609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3128: u = 35 + 3128*256 = 800803, B = 461262610, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 461262610 = 1 ∧ iter 121 4151363489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461262610 ↔ P 4151363489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46178345. -/
theorem cell7_meet : iter 16 461262610 = iter 16 4151363489 := by
  decide +kernel
/-- Cell 8 at j = 3128: u = 419 + 3128*512 = 1601955, B = 922726162, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 922726162 = 1 ∧ iter 160 8304535457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922726162 ↔ P 8304535457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 69282605. -/
theorem cell8_meet : iter 18 922726162 = iter 18 8304535457 := by
  decide +kernel
/-- Cell 9 at j = 3128: u = 675 + 3128*1024 = 3203747, B = 1845358354, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1845358354 = 1 ∧ iter 161 16608225185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1845358354 ↔ P 16608225185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 47. -/
theorem cell9_meet : iter 95 1845358354 = iter 95 16608225185 := by
  decide +kernel
/-- Cell 10 at j = 3128: u = 163 + 3128*2048 = 6406307, B = 3690032914, arrivals 108/157. -/
theorem cell10_arrivals :
    iter 108 3690032914 = 1 ∧ iter 157 33210296225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3690032914 ↔ P 33210296225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3690032914 ≠ iter k 33210296225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3128: u = 1187 + 3128*4096 = 12813475, B = 7380561682, arrivals 190/106. -/
theorem cell11_arrivals :
    iter 190 7380561682 = 1 ∧ iter 106 66425055137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7380561682 ↔ P 66425055137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7380561682 = iter 189 66425055137 := by
  decide +kernel
/-- Cell 12 at j = 3128: u = 7331 + 3128*8192 = 25631907, B = 14763978514, arrivals 75/164. -/
theorem cell12_arrivals :
    iter 75 14763978514 = 1 ∧ iter 164 132875806625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14763978514 ↔ P 132875806625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14763978514 ≠ iter k 132875806625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3128: u = 3235 + 3128*16384 = 51252387, B = 29521374994, arrivals 176/268. -/
theorem cell13_arrivals :
    iter 176 29521374994 = 1 ∧ iter 268 265692374945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29521374994 ↔ P 265692374945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 29521374994 = iter 267 265692374945 := by
  decide +kernel
/-- Cell 14 at j = 3128: u = 11427 + 3128*32768 = 102509731, B = 59045605138, arrivals 166/147. -/
theorem cell14_arrivals :
    iter 166 59045605138 = 1 ∧ iter 147 531410446241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59045605138 ↔ P 531410446241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59045605138 ≠ iter k 531410446241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3128: u = 27811 + 3128*131072 = 410021027, B = 236172111634, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 236172111634 = 1 ∧ iter 163 2125549004705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236172111634 ↔ P 2125549004705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 23404745. -/
theorem cell16_meet : iter 45 236172111634 = iter 45 2125549004705 := by
  decide +kernel
/-- Cell 17 at j = 3128: u = 224419 + 3128*262144 = 820210851, B = 472441450258, arrivals 115/115. -/
theorem cell17_arrivals :
    iter 115 472441450258 = 1 ∧ iter 115 4251973052321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472441450258 ↔ P 4251973052321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 6518. -/
theorem cell17_meet : iter 80 472441450258 = iter 80 4251973052321 := by
  decide +kernel
/-- Cell 18 at j = 3128: u = 93347 + 3128*524288 = 1640066211, B = 944678137618, arrivals 170/273. -/
theorem cell18_arrivals :
    iter 170 944678137618 = 1 ∧ iter 273 8502103238561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944678137618 ↔ P 8502103238561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 944678137618 ≠ iter k 8502103238561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3128: u = 409824419 + 3128*452984832 = 1417346378915, B = 816391514255122, arrivals 259/186. -/
theorem cell28_arrivals :
    iter 259 816391514255122 = 1 ∧ iter 186 7347523628296097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816391514255122 ↔ P 7347523628296097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 816391514255122 ≠ iter k 7347523628296097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3128: [1, 2, 6, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7207570 ≠ iter k 64868129 ∧
    iter k 14417938 ≠ iter k 129761441 ∧
    iter k 230678290 ≠ iter k 2076104609 ∧
    iter k 3690032914 ≠ iter k 33210296225 ∧
    iter k 14763978514 ≠ iter k 132875806625 ∧
    iter k 59045605138 ≠ iter k 531410446241 ∧
    iter k 944678137618 ≠ iter k 8502103238561 ∧
    iter k 816391514255122 ≠ iter k 7347523628296097 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3128
