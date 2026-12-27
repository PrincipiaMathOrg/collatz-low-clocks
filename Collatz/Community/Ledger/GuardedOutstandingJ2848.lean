set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2848.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2848, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2848 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2848.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2848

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










/-- Cell 0 at j = 2848: u = 0 + 2848*2 = 5696, B = 3280978, arrivals 136/155. -/
theorem cell0_arrivals :
    iter 136 3280978 = 1 ∧ iter 155 29528801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3280978 ↔ P 29528801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3280978 ≠ iter k 29528801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2848: u = 1 + 2848*4 = 11393, B = 6562450, arrivals 110/156. -/
theorem cell1_arrivals :
    iter 110 6562450 = 1 ∧ iter 156 59062049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6562450 ↔ P 59062049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6562450 = iter 155 59062049 := by
  decide +kernel
/-- Cell 2 at j = 2848: u = 7 + 2848*8 = 22791, B = 13127698, arrivals 111/138. -/
theorem cell2_arrivals :
    iter 111 13127698 = 1 ∧ iter 138 118149281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13127698 ↔ P 118149281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13127698 ≠ iter k 118149281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2848: u = 11 + 2848*16 = 45579, B = 26253586, arrivals 307/115. -/
theorem cell3_arrivals :
    iter 307 26253586 = 1 ∧ iter 115 236282273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26253586 ↔ P 236282273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 306, value 2. -/
theorem cell3_meet : iter 306 26253586 = iter 306 236282273 := by
  decide +kernel
/-- Cell 4 at j = 2848: u = 19 + 2848*32 = 91155, B = 52505362, arrivals 140/148. -/
theorem cell4_arrivals :
    iter 140 52505362 = 1 ∧ iter 148 472548257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52505362 ↔ P 472548257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 52505362 = iter 147 472548257 := by
  decide +kernel
/-- Cell 5 at j = 2848: u = 3 + 2848*64 = 182275, B = 104990482, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 104990482 = 1 ∧ iter 141 944914337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104990482 ↔ P 944914337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 6313664. -/
theorem cell5_meet : iter 31 104990482 = iter 31 944914337 := by
  decide +kernel
/-- Cell 6 at j = 2848: u = 99 + 2848*128 = 364643, B = 210034450, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 210034450 = 1 ∧ iter 134 1890310049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210034450 ↔ P 1890310049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 1871192. -/
theorem cell6_meet : iter 29 210034450 = iter 29 1890310049 := by
  decide +kernel
/-- Cell 7 at j = 2848: u = 35 + 2848*256 = 729123, B = 419974930, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 419974930 = 1 ∧ iter 162 3779774369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419974930 ↔ P 3779774369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42044915. -/
theorem cell7_meet : iter 16 419974930 = iter 16 3779774369 := by
  decide +kernel
/-- Cell 8 at j = 2848: u = 419 + 2848*512 = 1458595, B = 840150802, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 840150802 = 1 ∧ iter 120 7561357217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840150802 ↔ P 7561357217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 63082460. -/
theorem cell8_meet : iter 18 840150802 = iter 18 7561357217 := by
  decide +kernel
/-- Cell 9 at j = 2848: u = 675 + 2848*1024 = 2917027, B = 1680207634, arrivals 121/107. -/
theorem cell9_arrivals :
    iter 121 1680207634 = 1 ∧ iter 107 15121868705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1680207634 ↔ P 15121868705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 120, value 2. -/
theorem cell9_meet : iter 120 1680207634 = iter 120 15121868705 := by
  decide +kernel
/-- Cell 10 at j = 2848: u = 163 + 2848*2048 = 5832867, B = 3359731474, arrivals 146/165. -/
theorem cell10_arrivals :
    iter 146 3359731474 = 1 ∧ iter 165 30237583265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3359731474 ↔ P 30237583265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3359731474 ≠ iter k 30237583265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2848: u = 1187 + 2848*4096 = 11666595, B = 6719958802, arrivals 185/166. -/
theorem cell11_arrivals :
    iter 185 6719958802 = 1 ∧ iter 166 60479629217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6719958802 ↔ P 60479629217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6719958802 ≠ iter k 60479629217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2848: u = 7331 + 2848*8192 = 23338147, B = 13442772754, arrivals 124/167. -/
theorem cell12_arrivals :
    iter 124 13442772754 = 1 ∧ iter 167 120984954785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13442772754 ↔ P 120984954785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13442772754 ≠ iter k 120984954785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2848: u = 3235 + 2848*16384 = 46664867, B = 26878963474, arrivals 298/187. -/
theorem cell13_arrivals :
    iter 298 26878963474 = 1 ∧ iter 187 241910671265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26878963474 ↔ P 241910671265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26878963474 ≠ iter k 241910671265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2848: u = 11427 + 2848*32768 = 93334691, B = 53760782098, arrivals 196/196. -/
theorem cell14_arrivals :
    iter 196 53760782098 = 1 ∧ iter 196 483847038881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53760782098 ↔ P 483847038881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 6242366. -/
theorem cell14_meet : iter 105 53760782098 = iter 105 483847038881 := by
  decide +kernel
/-- Cell 16 at j = 2848: u = 27811 + 2848*131072 = 373320867, B = 215032819474, arrivals 228/301. -/
theorem cell16_arrivals :
    iter 228 215032819474 = 1 ∧ iter 301 1935295375265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215032819474 ↔ P 1935295375265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 215032819474 ≠ iter k 1935295375265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2848: u = 224419 + 2848*262144 = 746810531, B = 430162865938, arrivals 129/161. -/
theorem cell17_arrivals :
    iter 129 430162865938 = 1 ∧ iter 161 3871465793441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430162865938 ↔ P 3871465793441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 430162865938 = iter 160 3871465793441 := by
  decide +kernel
/-- Cell 18 at j = 2848: u = 93347 + 2848*524288 = 1493265571, B = 860120968978, arrivals 108/108. -/
theorem cell18_arrivals :
    iter 108 860120968978 = 1 ∧ iter 108 7741088720801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860120968978 ↔ P 7741088720801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 266672. -/
theorem cell18_meet : iter 66 860120968978 = iter 66 7741088720801 := by
  decide +kernel
/-- Cell 28 at j = 2848: u = 409824419 + 2848*452984832 = 1290510625955, B = 743334120550162, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 743334120550162 = 1 ∧ iter 216 6690007084951457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743334120550162 ↔ P 6690007084951457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 109, value 199794512. -/
theorem cell28_meet : iter 109 743334120550162 = iter 109 6690007084951457 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2848: [0, 2, 10, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3280978 ≠ iter k 29528801 ∧
    iter k 13127698 ≠ iter k 118149281 ∧
    iter k 3359731474 ≠ iter k 30237583265 ∧
    iter k 6719958802 ≠ iter k 60479629217 ∧
    iter k 13442772754 ≠ iter k 120984954785 ∧
    iter k 26878963474 ≠ iter k 241910671265 ∧
    iter k 215032819474 ≠ iter k 1935295375265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2848
