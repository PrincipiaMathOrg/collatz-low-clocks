set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3939.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3939, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3939 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3939.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3939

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










/-- Cell 0 at j = 3939: u = 0 + 3939*2 = 7878, B = 4537810, arrivals 62/146. -/
theorem cell0_arrivals :
    iter 62 4537810 = 1 ∧ iter 146 40840289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4537810 ↔ P 40840289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4537810 = iter 145 40840289 := by
  decide +kernel
/-- Cell 1 at j = 3939: u = 1 + 3939*4 = 15757, B = 9076114, arrivals 166/90. -/
theorem cell1_arrivals :
    iter 166 9076114 = 1 ∧ iter 90 81685025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9076114 ↔ P 81685025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9076114 = iter 165 81685025 := by
  decide +kernel
/-- Cell 2 at j = 3939: u = 7 + 3939*8 = 31519, B = 18155026, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 18155026 = 1 ∧ iter 91 163395233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18155026 ↔ P 163395233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 181961. -/
theorem cell2_meet : iter 32 18155026 = iter 32 163395233 := by
  decide +kernel
/-- Cell 3 at j = 3939: u = 11 + 3939*16 = 63035, B = 36308242, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 36308242 = 1 ∧ iter 122 326774177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36308242 ↔ P 326774177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 20. -/
theorem cell3_meet : iter 116 36308242 = iter 116 326774177 := by
  decide +kernel
/-- Cell 4 at j = 3939: u = 19 + 3939*32 = 126067, B = 72614674, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 72614674 = 1 ∧ iter 123 653532065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72614674 ↔ P 653532065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 431282. -/
theorem cell4_meet : iter 28 72614674 = iter 28 653532065 := by
  decide +kernel
/-- Cell 5 at j = 3939: u = 3 + 3939*64 = 252099, B = 145209106, arrivals 208/170. -/
theorem cell5_arrivals :
    iter 208 145209106 = 1 ∧ iter 170 1306881953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145209106 ↔ P 1306881953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 145209106 = iter 207 1306881953 := by
  decide +kernel
/-- Cell 6 at j = 3939: u = 99 + 3939*128 = 504291, B = 290471698, arrivals 163/95. -/
theorem cell6_arrivals :
    iter 163 290471698 = 1 ∧ iter 95 2614245281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290471698 ↔ P 2614245281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 290471698 = iter 162 2614245281 := by
  decide +kernel
/-- Cell 7 at j = 3939: u = 35 + 3939*256 = 1008419, B = 580849426, arrivals 275/134. -/
theorem cell7_arrivals :
    iter 275 580849426 = 1 ∧ iter 134 5227644833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580849426 ↔ P 5227644833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 580849426 ≠ iter k 5227644833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3939: u = 419 + 3939*512 = 2017187, B = 1161899794, arrivals 127/154. -/
theorem cell8_arrivals :
    iter 127 1161899794 = 1 ∧ iter 154 10457098145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161899794 ↔ P 10457098145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1161899794 ≠ iter k 10457098145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3939: u = 675 + 3939*1024 = 4034211, B = 2323705618, arrivals 90/239. -/
theorem cell9_arrivals :
    iter 90 2323705618 = 1 ∧ iter 239 20913350561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2323705618 ↔ P 20913350561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2323705618 ≠ iter k 20913350561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3939: u = 163 + 3939*2048 = 8067235, B = 4646727442, arrivals 91/129. -/
theorem cell10_arrivals :
    iter 91 4646727442 = 1 ∧ iter 129 41820546977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4646727442 ↔ P 41820546977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4646727442 = iter 128 41820546977 := by
  decide +kernel
/-- Cell 11 at j = 3939: u = 1187 + 3939*4096 = 16135331, B = 9293950738, arrivals 138/176. -/
theorem cell11_arrivals :
    iter 138 9293950738 = 1 ∧ iter 176 83645556641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9293950738 ↔ P 83645556641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9293950738 = iter 175 83645556641 := by
  decide +kernel
/-- Cell 12 at j = 3939: u = 7331 + 3939*8192 = 32275619, B = 18590756626, arrivals 158/131. -/
theorem cell12_arrivals :
    iter 158 18590756626 = 1 ∧ iter 131 167316809633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18590756626 ↔ P 167316809633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18590756626 ≠ iter k 167316809633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3939: u = 3235 + 3939*16384 = 64539811, B = 37174931218, arrivals 178/338. -/
theorem cell13_arrivals :
    iter 178 37174931218 = 1 ∧ iter 338 334574380961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37174931218 ↔ P 334574380961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 337, value 2. -/
theorem cell13_meet : iter 337 37174931218 = iter 337 334574380961 := by
  decide +kernel
/-- Cell 14 at j = 3939: u = 11427 + 3939*32768 = 129084579, B = 74352717586, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 74352717586 = 1 ∧ iter 141 669174458273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74352717586 ↔ P 669174458273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 3319517. -/
theorem cell14_meet : iter 62 74352717586 = iter 62 669174458273 := by
  decide +kernel
/-- Cell 16 at j = 3939: u = 27811 + 3939*131072 = 516320419, B = 297400561426, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 297400561426 = 1 ∧ iter 124 2676605052833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297400561426 ↔ P 2676605052833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 883177958. -/
theorem cell16_meet : iter 29 297400561426 = iter 29 2676605052833 := by
  decide +kernel
/-- Cell 17 at j = 3939: u = 224419 + 3939*262144 = 1032809635, B = 594898349842, arrivals 136/247. -/
theorem cell17_arrivals :
    iter 136 594898349842 = 1 ∧ iter 247 5354085148577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594898349842 ↔ P 5354085148577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 594898349842 ≠ iter k 5354085148577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3939: u = 93347 + 3939*524288 = 2065263779, B = 1189591936786, arrivals 137/159. -/
theorem cell18_arrivals :
    iter 137 1189591936786 = 1 ∧ iter 159 10706327431073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189591936786 ↔ P 10706327431073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 1189591936786 = iter 158 10706327431073 := by
  decide +kernel
/-- Cell 28 at j = 3939: u = 409824419 + 3939*452984832 = 1784717077667, B = 1027997036736274, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1027997036736274 = 1 ∧ iter 188 9251973330626465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027997036736274 ↔ P 9251973330626465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 25468722470. -/
theorem cell28_meet : iter 47 1027997036736274 = iter 47 9251973330626465 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3939: [7, 8, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 580849426 ≠ iter k 5227644833 ∧
    iter k 1161899794 ≠ iter k 10457098145 ∧
    iter k 2323705618 ≠ iter k 20913350561 ∧
    iter k 18590756626 ≠ iter k 167316809633 ∧
    iter k 594898349842 ≠ iter k 5354085148577 :=
  ⟨cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3939
