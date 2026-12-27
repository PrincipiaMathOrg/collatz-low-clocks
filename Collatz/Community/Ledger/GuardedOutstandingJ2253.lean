set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2253.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2253, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2253 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2253.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2253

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










/-- Cell 0 at j = 2253: u = 0 + 2253*2 = 4506, B = 2595538, arrivals 118/207. -/
theorem cell0_arrivals :
    iter 118 2595538 = 1 ∧ iter 207 23359841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2595538 ↔ P 23359841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2595538 ≠ iter k 23359841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2253: u = 1 + 2253*4 = 9013, B = 5191570, arrivals 51/135. -/
theorem cell1_arrivals :
    iter 51 5191570 = 1 ∧ iter 135 46724129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5191570 ↔ P 46724129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 5191570 = iter 134 46724129 := by
  decide +kernel
/-- Cell 2 at j = 2253: u = 7 + 2253*8 = 18031, B = 10385938, arrivals 52/136. -/
theorem cell2_arrivals :
    iter 52 10385938 = 1 ∧ iter 136 93473441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10385938 ↔ P 93473441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 10385938 = iter 135 93473441 := by
  decide +kernel
/-- Cell 3 at j = 2253: u = 11 + 2253*16 = 36059, B = 20770066, arrivals 137/137. -/
theorem cell3_arrivals :
    iter 137 20770066 = 1 ∧ iter 137 186930593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20770066 ↔ P 186930593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 911. -/
theorem cell3_meet : iter 108 20770066 = iter 108 186930593 := by
  decide +kernel
/-- Cell 4 at j = 2253: u = 19 + 2253*32 = 72115, B = 41538322, arrivals 138/138. -/
theorem cell4_arrivals :
    iter 138 41538322 = 1 ∧ iter 138 373844897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41538322 ↔ P 373844897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 911. -/
theorem cell4_meet : iter 109 41538322 = iter 109 373844897 := by
  decide +kernel
/-- Cell 5 at j = 2253: u = 3 + 2253*64 = 144195, B = 83056402, arrivals 212/174. -/
theorem cell5_arrivals :
    iter 212 83056402 = 1 ∧ iter 174 747507617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83056402 ↔ P 747507617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 83056402 = iter 211 747507617 := by
  decide +kernel
/-- Cell 6 at j = 2253: u = 99 + 2253*128 = 288483, B = 166166290, arrivals 148/251. -/
theorem cell6_arrivals :
    iter 148 166166290 = 1 ∧ iter 251 1495496609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166166290 ↔ P 1495496609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166166290 ≠ iter k 1495496609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2253: u = 35 + 2253*256 = 576803, B = 332238610, arrivals 84/73. -/
theorem cell7_arrivals :
    iter 84 332238610 = 1 ∧ iter 73 2990147489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332238610 ↔ P 2990147489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 332238610 ≠ iter k 2990147489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2253: u = 419 + 2253*512 = 1153955, B = 664678162, arrivals 123/253. -/
theorem cell8_arrivals :
    iter 123 664678162 = 1 ∧ iter 253 5982103457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664678162 ↔ P 5982103457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 252, value 2. -/
theorem cell8_meet : iter 252 664678162 = iter 252 5982103457 := by
  decide +kernel
/-- Cell 9 at j = 2253: u = 675 + 2253*1024 = 2307747, B = 1329262354, arrivals 127/254. -/
theorem cell9_arrivals :
    iter 127 1329262354 = 1 ∧ iter 254 11963361185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1329262354 ↔ P 11963361185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1329262354 ≠ iter k 11963361185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2253: u = 163 + 2253*2048 = 4614307, B = 2657840914, arrivals 144/128. -/
theorem cell10_arrivals :
    iter 144 2657840914 = 1 ∧ iter 128 23920568225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2657840914 ↔ P 23920568225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2657840914 = iter 143 23920568225 := by
  decide +kernel
/-- Cell 11 at j = 2253: u = 1187 + 2253*4096 = 9229475, B = 5316177682, arrivals 199/134. -/
theorem cell11_arrivals :
    iter 199 5316177682 = 1 ∧ iter 134 47845599137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5316177682 ↔ P 47845599137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5316177682 ≠ iter k 47845599137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2253: u = 7331 + 2253*8192 = 18463907, B = 10635210514, arrivals 322/154. -/
theorem cell12_arrivals :
    iter 322 10635210514 = 1 ∧ iter 154 95716894625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10635210514 ↔ P 95716894625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 321, value 2. -/
theorem cell12_meet : iter 321 10635210514 = iter 321 95716894625 := by
  decide +kernel
/-- Cell 13 at j = 2253: u = 3235 + 2253*16384 = 36916387, B = 21263838994, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 21263838994 = 1 ∧ iter 147 191374550945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21263838994 ↔ P 191374550945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 1777997. -/
theorem cell13_meet : iter 50 21263838994 = iter 50 191374550945 := by
  decide +kernel
/-- Cell 14 at j = 2253: u = 11427 + 2253*32768 = 73837731, B = 42530533138, arrivals 118/137. -/
theorem cell14_arrivals :
    iter 118 42530533138 = 1 ∧ iter 137 382774798241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42530533138 ↔ P 382774798241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42530533138 ≠ iter k 382774798241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2253: u = 27811 + 2253*131072 = 295333027, B = 170111823634, arrivals 234/150. -/
theorem cell16_arrivals :
    iter 234 170111823634 = 1 ∧ iter 150 1531006412705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170111823634 ↔ P 1531006412705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 170111823634 = iter 233 1531006412705 := by
  decide +kernel
/-- Cell 17 at j = 2253: u = 224419 + 2253*262144 = 590834851, B = 340320874258, arrivals 140/151. -/
theorem cell17_arrivals :
    iter 140 340320874258 = 1 ∧ iter 151 3062887868321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340320874258 ↔ P 3062887868321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 340320874258 ≠ iter k 3062887868321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2253: u = 93347 + 2253*524288 = 1181314211, B = 680436985618, arrivals 152/160. -/
theorem cell18_arrivals :
    iter 152 680436985618 = 1 ∧ iter 160 6123932870561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680436985618 ↔ P 6123932870561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 680436985618 = iter 159 6123932870561 := by
  decide +kernel
/-- Cell 28 at j = 2253: u = 409824419 + 2253*452984832 = 1020984650915, B = 588087158927122, arrivals 195/287. -/
theorem cell28_arrivals :
    iter 195 588087158927122 = 1 ∧ iter 287 5292784430344097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588087158927122 ↔ P 5292784430344097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 588087158927122 = iter 286 5292784430344097 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2253: [0, 6, 7, 9, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2595538 ≠ iter k 23359841 ∧
    iter k 166166290 ≠ iter k 1495496609 ∧
    iter k 332238610 ≠ iter k 2990147489 ∧
    iter k 1329262354 ≠ iter k 11963361185 ∧
    iter k 5316177682 ≠ iter k 47845599137 ∧
    iter k 42530533138 ≠ iter k 382774798241 ∧
    iter k 340320874258 ≠ iter k 3062887868321 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2253
