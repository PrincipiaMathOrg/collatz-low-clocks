set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1505.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1505, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1505 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1505.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1505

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










/-- Cell 0 at j = 1505: u = 0 + 1505*2 = 3010, B = 1733842, arrivals 135/105. -/
theorem cell0_arrivals :
    iter 135 1733842 = 1 ∧ iter 105 15604577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1733842 ↔ P 15604577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1733842 = iter 134 15604577 := by
  decide +kernel
/-- Cell 1 at j = 1505: u = 1 + 1505*4 = 6021, B = 3468178, arrivals 125/87. -/
theorem cell1_arrivals :
    iter 125 3468178 = 1 ∧ iter 87 31213601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3468178 ↔ P 31213601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 3468178 = iter 124 31213601 := by
  decide +kernel
/-- Cell 2 at j = 1505: u = 7 + 1505*8 = 12047, B = 6939154, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 6939154 = 1 ∧ iter 91 62452385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6939154 ↔ P 62452385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 68, value 3530. -/
theorem cell2_meet : iter 68 6939154 = iter 68 62452385 := by
  decide +kernel
/-- Cell 3 at j = 1505: u = 11 + 1505*16 = 24091, B = 13876498, arrivals 127/146. -/
theorem cell3_arrivals :
    iter 127 13876498 = 1 ∧ iter 146 124888481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13876498 ↔ P 124888481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13876498 ≠ iter k 124888481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1505: u = 19 + 1505*32 = 48179, B = 27751186, arrivals 74/223. -/
theorem cell4_arrivals :
    iter 74 27751186 = 1 ∧ iter 223 249760673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27751186 ↔ P 249760673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27751186 ≠ iter k 249760673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1505: u = 3 + 1505*64 = 96323, B = 55482130, arrivals 129/110. -/
theorem cell5_arrivals :
    iter 129 55482130 = 1 ∧ iter 110 499339169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55482130 ↔ P 499339169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55482130 ≠ iter k 499339169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1505: u = 99 + 1505*128 = 192739, B = 111017746, arrivals 95/125. -/
theorem cell6_arrivals :
    iter 95 111017746 = 1 ∧ iter 125 999159713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111017746 ↔ P 999159713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 111017746 = iter 124 999159713 := by
  decide +kernel
/-- Cell 7 at j = 1505: u = 35 + 1505*256 = 385315, B = 221941522, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 221941522 = 1 ∧ iter 150 1997473697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221941522 ↔ P 1997473697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 33328820. -/
theorem cell7_meet : iter 17 221941522 = iter 17 1997473697 := by
  decide +kernel
/-- Cell 8 at j = 1505: u = 419 + 1505*512 = 770979, B = 444083986, arrivals 113/97. -/
theorem cell8_arrivals :
    iter 113 444083986 = 1 ∧ iter 97 3996755873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444083986 ↔ P 3996755873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 112, value 2. -/
theorem cell8_meet : iter 112 444083986 = iter 112 3996755873 := by
  decide +kernel
/-- Cell 9 at j = 1505: u = 675 + 1505*1024 = 1541795, B = 888074002, arrivals 236/236. -/
theorem cell9_arrivals :
    iter 236 888074002 = 1 ∧ iter 236 7992666017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888074002 ↔ P 7992666017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 56261891. -/
theorem cell9_meet : iter 23 888074002 = iter 23 7992666017 := by
  decide +kernel
/-- Cell 10 at j = 1505: u = 163 + 1505*2048 = 3082403, B = 1775464210, arrivals 129/115. -/
theorem cell10_arrivals :
    iter 129 1775464210 = 1 ∧ iter 115 15979177889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1775464210 ↔ P 15979177889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 1775464210 = iter 128 15979177889 := by
  decide +kernel
/-- Cell 11 at j = 1505: u = 1187 + 1505*4096 = 6165667, B = 3551424274, arrivals 219/130. -/
theorem cell11_arrivals :
    iter 219 3551424274 = 1 ∧ iter 130 31962818465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3551424274 ↔ P 31962818465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3551424274 ≠ iter k 31962818465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1505: u = 7331 + 1505*8192 = 12336291, B = 7105703698, arrivals 101/296. -/
theorem cell12_arrivals :
    iter 101 7105703698 = 1 ∧ iter 296 63951333281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7105703698 ↔ P 63951333281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7105703698 ≠ iter k 63951333281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1505: u = 3235 + 1505*16384 = 24661155, B = 14204825362, arrivals 202/164. -/
theorem cell13_arrivals :
    iter 202 14204825362 = 1 ∧ iter 164 127843428257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14204825362 ↔ P 127843428257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 14204825362 = iter 201 127843428257 := by
  decide +kernel
/-- Cell 14 at j = 1505: u = 11427 + 1505*32768 = 49327267, B = 28412505874, arrivals 222/130. -/
theorem cell14_arrivals :
    iter 222 28412505874 = 1 ∧ iter 130 255712552865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28412505874 ↔ P 255712552865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 28412505874 = iter 221 255712552865 := by
  decide +kernel
/-- Cell 16 at j = 1505: u = 27811 + 1505*131072 = 197291171, B = 113639714578, arrivals 135/243. -/
theorem cell16_arrivals :
    iter 135 113639714578 = 1 ∧ iter 243 1022757431201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113639714578 ↔ P 1022757431201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 242, value 2. -/
theorem cell16_meet : iter 242 113639714578 = iter 242 1022757431201 := by
  decide +kernel
/-- Cell 17 at j = 1505: u = 224419 + 1505*262144 = 394751139, B = 227376656146, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 227376656146 = 1 ∧ iter 152 2046389905313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227376656146 ↔ P 2046389905313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 5007359. -/
theorem cell17_meet : iter 44 227376656146 = iter 44 2046389905313 := by
  decide +kernel
/-- Cell 18 at j = 1505: u = 93347 + 1505*524288 = 789146787, B = 454548549394, arrivals 153/169. -/
theorem cell18_arrivals :
    iter 153 454548549394 = 1 ∧ iter 169 4090936944545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454548549394 ↔ P 4090936944545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 454548549394 = iter 168 4090936944545 := by
  decide +kernel
/-- Cell 28 at j = 1505: u = 409824419 + 1505*452984832 = 682151996579, B = 392919550029586, arrivals 174/177. -/
theorem cell28_arrivals :
    iter 174 392919550029586 = 1 ∧ iter 177 3536275950266273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392919550029586 ↔ P 3536275950266273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 392919550029586 ≠ iter k 3536275950266273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1505: [3, 4, 5, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13876498 ≠ iter k 124888481 ∧
    iter k 27751186 ≠ iter k 249760673 ∧
    iter k 55482130 ≠ iter k 499339169 ∧
    iter k 3551424274 ≠ iter k 31962818465 ∧
    iter k 7105703698 ≠ iter k 63951333281 ∧
    iter k 392919550029586 ≠ iter k 3536275950266273 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1505
