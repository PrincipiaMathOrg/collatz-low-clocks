set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 690.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 690, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 690 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 690.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ690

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










/-- Cell 0 at j = 690: u = 0 + 690*2 = 1380, B = 794962, arrivals 153/69. -/
theorem cell0_arrivals :
    iter 153 794962 = 1 ∧ iter 69 7154657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794962 ↔ P 7154657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 794962 = iter 152 7154657 := by
  decide +kernel
/-- Cell 1 at j = 690: u = 1 + 690*4 = 2761, B = 1590418, arrivals 116/70. -/
theorem cell1_arrivals :
    iter 116 1590418 = 1 ∧ iter 70 14313761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1590418 ↔ P 14313761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 1590418 = iter 115 14313761 := by
  decide +kernel
/-- Cell 2 at j = 690: u = 7 + 690*8 = 5527, B = 3183634, arrivals 52/120. -/
theorem cell2_arrivals :
    iter 52 3183634 = 1 ∧ iter 120 28652705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3183634 ↔ P 28652705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 3183634 = iter 119 28652705 := by
  decide +kernel
/-- Cell 3 at j = 690: u = 11 + 690*16 = 11051, B = 6365458, arrivals 129/110. -/
theorem cell3_arrivals :
    iter 129 6365458 = 1 ∧ iter 110 57289121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6365458 ↔ P 57289121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6365458 ≠ iter k 57289121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 690: u = 19 + 690*32 = 22099, B = 12729106, arrivals 76/138. -/
theorem cell4_arrivals :
    iter 76 12729106 = 1 ∧ iter 138 114561953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12729106 ↔ P 114561953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 12729106 = iter 137 114561953 := by
  decide +kernel
/-- Cell 5 at j = 690: u = 3 + 690*64 = 44163, B = 25437970, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 25437970 = 1 ∧ iter 158 228941729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25437970 ↔ P 228941729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 1359758. -/
theorem cell5_meet : iter 28 25437970 = iter 28 228941729 := by
  decide +kernel
/-- Cell 6 at j = 690: u = 99 + 690*128 = 88419, B = 50929426, arrivals 132/159. -/
theorem cell6_arrivals :
    iter 132 50929426 = 1 ∧ iter 159 458364833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50929426 ↔ P 458364833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 50929426 ≠ iter k 458364833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 690: u = 35 + 690*256 = 176675, B = 101764882, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 101764882 = 1 ∧ iter 160 915883937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101764882 ↔ P 915883937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 38, value 3872630. -/
theorem cell7_meet : iter 38 101764882 = iter 38 915883937 := by
  decide +kernel
/-- Cell 8 at j = 690: u = 419 + 690*512 = 353699, B = 203730706, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 203730706 = 1 ∧ iter 115 1833576353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203730706 ↔ P 1833576353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 34418378. -/
theorem cell8_meet : iter 20 203730706 = iter 20 1833576353 := by
  decide +kernel
/-- Cell 9 at j = 690: u = 675 + 690*1024 = 707235, B = 407367442, arrivals 105/189. -/
theorem cell9_arrivals :
    iter 105 407367442 = 1 ∧ iter 189 3666306977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407367442 ↔ P 3666306977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 407367442 = iter 188 3666306977 := by
  decide +kernel
/-- Cell 10 at j = 690: u = 163 + 690*2048 = 1413283, B = 814051090, arrivals 182/182. -/
theorem cell10_arrivals :
    iter 182 814051090 = 1 ∧ iter 182 7326459809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814051090 ↔ P 7326459809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 2904221. -/
theorem cell10_meet : iter 43 814051090 = iter 43 7326459809 := by
  decide +kernel
/-- Cell 11 at j = 690: u = 1187 + 690*4096 = 2827427, B = 1628598034, arrivals 110/221. -/
theorem cell11_arrivals :
    iter 110 1628598034 = 1 ∧ iter 221 14657382305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1628598034 ↔ P 14657382305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1628598034 ≠ iter k 14657382305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 690: u = 7331 + 690*8192 = 5659811, B = 3260051218, arrivals 184/146. -/
theorem cell12_arrivals :
    iter 184 3260051218 = 1 ∧ iter 146 29340460961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3260051218 ↔ P 29340460961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 3260051218 = iter 183 29340460961 := by
  decide +kernel
/-- Cell 13 at j = 690: u = 3235 + 690*16384 = 11308195, B = 6513520402, arrivals 166/82. -/
theorem cell13_arrivals :
    iter 166 6513520402 = 1 ∧ iter 82 58621683617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6513520402 ↔ P 58621683617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 6513520402 = iter 165 58621683617 := by
  decide +kernel
/-- Cell 14 at j = 690: u = 11427 + 690*32768 = 22621347, B = 13029895954, arrivals 194/113. -/
theorem cell14_arrivals :
    iter 194 13029895954 = 1 ∧ iter 113 117269063585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13029895954 ↔ P 117269063585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13029895954 ≠ iter k 117269063585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 690: u = 27811 + 690*131072 = 90467491, B = 52109274898, arrivals 112/199. -/
theorem cell16_arrivals :
    iter 112 52109274898 = 1 ∧ iter 199 468983474081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52109274898 ↔ P 468983474081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 52109274898 ≠ iter k 468983474081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 690: u = 224419 + 690*262144 = 181103779, B = 104315776786, arrivals 162/151. -/
theorem cell17_arrivals :
    iter 162 104315776786 = 1 ∧ iter 151 938841991073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104315776786 ↔ P 938841991073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 104315776786 ≠ iter k 938841991073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 690: u = 93347 + 690*524288 = 361852067, B = 208426790674, arrivals 190/255. -/
theorem cell18_arrivals :
    iter 190 208426790674 = 1 ∧ iter 255 1875841116065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208426790674 ↔ P 1875841116065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 208426790674 ≠ iter k 1875841116065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 690: u = 409824419 + 690*452984832 = 312969358499, B = 180270350495506, arrivals 260/176. -/
theorem cell28_arrivals :
    iter 260 180270350495506 = 1 ∧ iter 176 1622433154459553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180270350495506 ↔ P 1622433154459553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 180270350495506 = iter 259 1622433154459553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 690: [3, 6, 11, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6365458 ≠ iter k 57289121 ∧
    iter k 50929426 ≠ iter k 458364833 ∧
    iter k 1628598034 ≠ iter k 14657382305 ∧
    iter k 13029895954 ≠ iter k 117269063585 ∧
    iter k 52109274898 ≠ iter k 468983474081 ∧
    iter k 104315776786 ≠ iter k 938841991073 ∧
    iter k 208426790674 ≠ iter k 1875841116065 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ690
