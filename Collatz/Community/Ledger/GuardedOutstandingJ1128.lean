set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1128.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1128, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1128 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1128.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1128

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










/-- Cell 0 at j = 1128: u = 0 + 1128*2 = 2256, B = 1299538, arrivals 84/103. -/
theorem cell0_arrivals :
    iter 84 1299538 = 1 ∧ iter 103 11695841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1299538 ↔ P 11695841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1299538 ≠ iter k 11695841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1128: u = 1 + 1128*4 = 4513, B = 2599570, arrivals 150/123. -/
theorem cell1_arrivals :
    iter 150 2599570 = 1 ∧ iter 123 23396129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2599570 ↔ P 23396129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2599570 ≠ iter k 23396129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1128: u = 7 + 1128*8 = 9031, B = 5201938, arrivals 124/143. -/
theorem cell2_arrivals :
    iter 124 5201938 = 1 ∧ iter 143 46817441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5201938 ↔ P 46817441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5201938 ≠ iter k 46817441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1128: u = 11 + 1128*16 = 18059, B = 10402066, arrivals 144/152. -/
theorem cell3_arrivals :
    iter 144 10402066 = 1 ∧ iter 152 93618593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10402066 ↔ P 93618593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 10402066 = iter 151 93618593 := by
  decide +kernel
/-- Cell 4 at j = 1128: u = 19 + 1128*32 = 36115, B = 20802322, arrivals 126/107. -/
theorem cell4_arrivals :
    iter 126 20802322 = 1 ∧ iter 107 187220897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20802322 ↔ P 187220897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20802322 ≠ iter k 187220897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1128: u = 3 + 1128*64 = 72195, B = 41584402, arrivals 176/154. -/
theorem cell5_arrivals :
    iter 176 41584402 = 1 ∧ iter 154 374259617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41584402 ↔ P 374259617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 41584402 = iter 175 374259617 := by
  decide +kernel
/-- Cell 6 at j = 1128: u = 99 + 1128*128 = 144483, B = 83222290, arrivals 71/123. -/
theorem cell6_arrivals :
    iter 71 83222290 = 1 ∧ iter 123 749000609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83222290 ↔ P 749000609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 83222290 = iter 122 749000609 := by
  decide +kernel
/-- Cell 7 at j = 1128: u = 35 + 1128*256 = 288803, B = 166350610, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 166350610 = 1 ∧ iter 91 1497155489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166350610 ↔ P 1497155489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16653845. -/
theorem cell7_meet : iter 16 166350610 = iter 16 1497155489 := by
  decide +kernel
/-- Cell 8 at j = 1128: u = 419 + 1128*512 = 577955, B = 332902162, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 332902162 = 1 ∧ iter 125 2996119457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332902162 ↔ P 2996119457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 24995855. -/
theorem cell8_meet : iter 18 332902162 = iter 18 2996119457 := by
  decide +kernel
/-- Cell 9 at j = 1128: u = 675 + 1128*1024 = 1155747, B = 665710354, arrivals 112/158. -/
theorem cell9_arrivals :
    iter 112 665710354 = 1 ∧ iter 158 5991393185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665710354 ↔ P 5991393185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 665710354 = iter 157 5991393185 := by
  decide +kernel
/-- Cell 10 at j = 1128: u = 163 + 1128*2048 = 2310307, B = 1330736914, arrivals 78/178. -/
theorem cell10_arrivals :
    iter 78 1330736914 = 1 ∧ iter 178 11976632225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1330736914 ↔ P 11976632225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1330736914 = iter 177 11976632225 := by
  decide +kernel
/-- Cell 11 at j = 1128: u = 1187 + 1128*4096 = 4621475, B = 2661969682, arrivals 128/160. -/
theorem cell11_arrivals :
    iter 128 2661969682 = 1 ∧ iter 160 23957727137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2661969682 ↔ P 23957727137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 2661969682 = iter 159 23957727137 := by
  decide +kernel
/-- Cell 12 at j = 1128: u = 7331 + 1128*8192 = 9247907, B = 5326794514, arrivals 134/218. -/
theorem cell12_arrivals :
    iter 134 5326794514 = 1 ∧ iter 218 47941150625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5326794514 ↔ P 47941150625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 5326794514 = iter 217 47941150625 := by
  decide +kernel
/-- Cell 13 at j = 1128: u = 3235 + 1128*16384 = 18484387, B = 10647006994, arrivals 227/181. -/
theorem cell13_arrivals :
    iter 227 10647006994 = 1 ∧ iter 181 95823062945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10647006994 ↔ P 95823062945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 10647006994 = iter 226 95823062945 := by
  decide +kernel
/-- Cell 14 at j = 1128: u = 11427 + 1128*32768 = 36973731, B = 21296869138, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 21296869138 = 1 ∧ iter 155 191671822241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21296869138 ↔ P 191671822241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 47433314. -/
theorem cell14_meet : iter 31 21296869138 = iter 31 191671822241 := by
  decide +kernel
/-- Cell 16 at j = 1128: u = 27811 + 1128*131072 = 147877027, B = 85177167634, arrivals 149/260. -/
theorem cell16_arrivals :
    iter 149 85177167634 = 1 ∧ iter 260 766594508705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85177167634 ↔ P 766594508705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 85177167634 ≠ iter k 766594508705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1128: u = 224419 + 1128*262144 = 295922851, B = 170451562258, arrivals 120/231. -/
theorem cell17_arrivals :
    iter 120 170451562258 = 1 ∧ iter 231 1534064060321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170451562258 ↔ P 1534064060321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 170451562258 ≠ iter k 1534064060321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1128: u = 93347 + 1128*524288 = 591490211, B = 340698361618, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 340698361618 = 1 ∧ iter 167 3066285254561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340698361618 ↔ P 3066285254561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 25067. -/
theorem cell18_meet : iter 76 340698361618 = iter 76 3066285254561 := by
  decide +kernel
/-- Cell 28 at j = 1128: u = 409824419 + 1128*452984832 = 511376714915, B = 294552987791122, arrivals 256/313. -/
theorem cell28_arrivals :
    iter 256 294552987791122 = 1 ∧ iter 313 2650976890120097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294552987791122 ↔ P 2650976890120097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 294552987791122 ≠ iter k 2650976890120097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1128: [0, 1, 2, 4, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1299538 ≠ iter k 11695841 ∧
    iter k 2599570 ≠ iter k 23396129 ∧
    iter k 5201938 ≠ iter k 46817441 ∧
    iter k 20802322 ≠ iter k 187220897 ∧
    iter k 85177167634 ≠ iter k 766594508705 ∧
    iter k 170451562258 ≠ iter k 1534064060321 ∧
    iter k 294552987791122 ≠ iter k 2650976890120097 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1128
