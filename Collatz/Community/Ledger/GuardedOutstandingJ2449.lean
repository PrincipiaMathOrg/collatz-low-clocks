set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2449.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2449, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2449 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2449.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2449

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










/-- Cell 0 at j = 2449: u = 0 + 2449*2 = 4898, B = 2821330, arrivals 55/177. -/
theorem cell0_arrivals :
    iter 55 2821330 = 1 ∧ iter 177 25391969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2821330 ↔ P 25391969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2821330 = iter 176 25391969 := by
  decide +kernel
/-- Cell 1 at j = 2449: u = 1 + 2449*4 = 9797, B = 5643154, arrivals 132/132. -/
theorem cell1_arrivals :
    iter 132 5643154 = 1 ∧ iter 132 50788385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5643154 ↔ P 50788385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 67034. -/
theorem cell1_meet : iter 27 5643154 = iter 27 50788385 := by
  decide +kernel
/-- Cell 2 at j = 2449: u = 7 + 2449*8 = 19599, B = 11289106, arrivals 57/122. -/
theorem cell2_arrivals :
    iter 57 11289106 = 1 ∧ iter 122 101601953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11289106 ↔ P 101601953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11289106 ≠ iter k 101601953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2449: u = 11 + 2449*16 = 39195, B = 22576402, arrivals 123/180. -/
theorem cell3_arrivals :
    iter 123 22576402 = 1 ∧ iter 180 203187617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22576402 ↔ P 203187617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22576402 ≠ iter k 203187617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2449: u = 19 + 2449*32 = 78387, B = 45150994, arrivals 124/135. -/
theorem cell4_arrivals :
    iter 124 45150994 = 1 ∧ iter 135 406358945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45150994 ↔ P 406358945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45150994 ≠ iter k 406358945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2449: u = 3 + 2449*64 = 156739, B = 90281746, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 90281746 = 1 ∧ iter 125 812535713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90281746 ↔ P 812535713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 70, value 34445. -/
theorem cell5_meet : iter 70 90281746 = iter 70 812535713 := by
  decide +kernel
/-- Cell 6 at j = 2449: u = 99 + 2449*128 = 313571, B = 180616978, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 180616978 = 1 ∧ iter 126 1625552801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180616978 ↔ P 1625552801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 15256766. -/
theorem cell6_meet : iter 21 180616978 = iter 21 1625552801 := by
  decide +kernel
/-- Cell 7 at j = 2449: u = 35 + 2449*256 = 626979, B = 361139986, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 361139986 = 1 ∧ iter 184 3250259873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361139986 ↔ P 3250259873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 54232166. -/
theorem cell7_meet : iter 17 361139986 = iter 17 3250259873 := by
  decide +kernel
/-- Cell 8 at j = 2449: u = 419 + 2449*512 = 1254307, B = 722480914, arrivals 185/112. -/
theorem cell8_arrivals :
    iter 185 722480914 = 1 ∧ iter 112 6502328225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722480914 ↔ P 6502328225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 722480914 ≠ iter k 6502328225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2449: u = 675 + 2449*1024 = 2508451, B = 1444867858, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1444867858 = 1 ∧ iter 186 13003810721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1444867858 ↔ P 13003810721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 120, value 47. -/
theorem cell9_meet : iter 120 1444867858 = iter 120 13003810721 := by
  decide +kernel
/-- Cell 10 at j = 2449: u = 163 + 2449*2048 = 5015715, B = 2889051922, arrivals 84/98. -/
theorem cell10_arrivals :
    iter 84 2889051922 = 1 ∧ iter 98 26001467297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2889051922 ↔ P 26001467297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 2. -/
theorem cell10_meet : iter 97 2889051922 = iter 97 26001467297 := by
  decide +kernel
/-- Cell 11 at j = 2449: u = 1187 + 2449*4096 = 10032291, B = 5778599698, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 5778599698 = 1 ∧ iter 169 52007397281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5778599698 ↔ P 52007397281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 347499416. -/
theorem cell11_meet : iter 31 5778599698 = iter 31 52007397281 := by
  decide +kernel
/-- Cell 12 at j = 2449: u = 7331 + 2449*8192 = 20069539, B = 11560054546, arrivals 132/173. -/
theorem cell12_arrivals :
    iter 132 11560054546 = 1 ∧ iter 173 104040490913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11560054546 ↔ P 104040490913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11560054546 ≠ iter k 104040490913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2449: u = 3235 + 2449*16384 = 40127651, B = 23113527058, arrivals 190/217. -/
theorem cell13_arrivals :
    iter 190 23113527058 = 1 ∧ iter 217 208021743521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23113527058 ↔ P 208021743521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23113527058 ≠ iter k 208021743521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2449: u = 11427 + 2449*32768 = 80260259, B = 46229909266, arrivals 134/126. -/
theorem cell14_arrivals :
    iter 134 46229909266 = 1 ∧ iter 126 416069183393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46229909266 ↔ P 416069183393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 46229909266 = iter 133 416069183393 := by
  decide +kernel
/-- Cell 16 at j = 2449: u = 27811 + 2449*131072 = 321023139, B = 184909328146, arrivals 220/220. -/
theorem cell16_arrivals :
    iter 220 184909328146 = 1 ∧ iter 220 1664183953313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184909328146 ↔ P 1664183953313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 1765127. -/
theorem cell16_meet : iter 88 184909328146 = iter 88 1664183953313 := by
  decide +kernel
/-- Cell 17 at j = 2449: u = 224419 + 2449*262144 = 642215075, B = 369915883282, arrivals 121/175. -/
theorem cell17_arrivals :
    iter 121 369915883282 = 1 ∧ iter 175 3329242949537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369915883282 ↔ P 3329242949537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 369915883282 = iter 174 3329242949537 := by
  decide +kernel
/-- Cell 18 at j = 2449: u = 93347 + 2449*524288 = 1284074659, B = 739627003666, arrivals 195/344. -/
theorem cell18_arrivals :
    iter 195 739627003666 = 1 ∧ iter 344 6656643032993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739627003666 ↔ P 6656643032993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 739627003666 ≠ iter k 6656643032993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2449: u = 409824419 + 2449*452984832 = 1109769677987, B = 639227334520594, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 639227334520594 = 1 ∧ iter 162 5753046010685345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639227334520594 ↔ P 5753046010685345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 1670299823. -/
theorem cell28_meet : iter 55 639227334520594 = iter 55 5753046010685345 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2449: [2, 3, 4, 8, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11289106 ≠ iter k 101601953 ∧
    iter k 22576402 ≠ iter k 203187617 ∧
    iter k 45150994 ≠ iter k 406358945 ∧
    iter k 722480914 ≠ iter k 6502328225 ∧
    iter k 11560054546 ≠ iter k 104040490913 ∧
    iter k 23113527058 ≠ iter k 208021743521 ∧
    iter k 739627003666 ≠ iter k 6656643032993 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2449
