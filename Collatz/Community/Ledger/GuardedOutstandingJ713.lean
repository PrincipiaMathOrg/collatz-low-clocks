set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 713.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 713, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 713 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 713.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ713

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










/-- Cell 0 at j = 713: u = 0 + 713*2 = 1426, B = 821458, arrivals 42/126. -/
theorem cell0_arrivals :
    iter 42 821458 = 1 ∧ iter 126 7393121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821458 ↔ P 7393121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 821458 = iter 125 7393121 := by
  decide +kernel
/-- Cell 1 at j = 713: u = 1 + 713*4 = 2853, B = 1643410, arrivals 78/97. -/
theorem cell1_arrivals :
    iter 78 1643410 = 1 ∧ iter 97 14790689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1643410 ↔ P 14790689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1643410 ≠ iter k 14790689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 713: u = 7 + 713*8 = 5711, B = 3289618, arrivals 79/136. -/
theorem cell2_arrivals :
    iter 79 3289618 = 1 ∧ iter 136 29606561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3289618 ↔ P 29606561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3289618 ≠ iter k 29606561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 713: u = 11 + 713*16 = 11419, B = 6577426, arrivals 164/80. -/
theorem cell3_arrivals :
    iter 164 6577426 = 1 ∧ iter 80 59196833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6577426 ↔ P 59196833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 6577426 = iter 163 59196833 := by
  decide +kernel
/-- Cell 4 at j = 713: u = 19 + 713*32 = 22835, B = 13153042, arrivals 203/203. -/
theorem cell4_arrivals :
    iter 203 13153042 = 1 ∧ iter 203 118377377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13153042 ↔ P 118377377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 375401. -/
theorem cell4_meet : iter 40 13153042 = iter 40 118377377 := by
  decide +kernel
/-- Cell 5 at j = 713: u = 3 + 713*64 = 45635, B = 26285842, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 26285842 = 1 ∧ iter 131 236572577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26285842 ↔ P 236572577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 6661118. -/
theorem cell5_meet : iter 21 26285842 = iter 21 236572577 := by
  decide +kernel
/-- Cell 6 at j = 713: u = 99 + 713*128 = 91363, B = 52625170, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 52625170 = 1 ∧ iter 102 473626529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52625170 ↔ P 473626529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 8890526. -/
theorem cell6_meet : iter 20 52625170 = iter 20 473626529 := by
  decide +kernel
/-- Cell 7 at j = 713: u = 35 + 713*256 = 182563, B = 105156370, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 105156370 = 1 ∧ iter 103 946407329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105156370 ↔ P 946407329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 15791267. -/
theorem cell7_meet : iter 17 105156370 = iter 17 946407329 := by
  decide +kernel
/-- Cell 8 at j = 713: u = 419 + 713*512 = 365475, B = 210513682, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 210513682 = 1 ∧ iter 85 1894623137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210513682 ↔ P 1894623137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 11854766. -/
theorem cell8_meet : iter 20 210513682 = iter 20 1894623137 := by
  decide +kernel
/-- Cell 9 at j = 713: u = 675 + 713*1024 = 730787, B = 420933394, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 420933394 = 1 ∧ iter 143 3788400545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420933394 ↔ P 3788400545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 11852120. -/
theorem cell9_meet : iter 21 420933394 = iter 21 3788400545 := by
  decide +kernel
/-- Cell 10 at j = 713: u = 163 + 713*2048 = 1460387, B = 841182994, arrivals 136/247. -/
theorem cell10_arrivals :
    iter 136 841182994 = 1 ∧ iter 247 7570646945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841182994 ↔ P 7570646945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 841182994 ≠ iter k 7570646945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 713: u = 1187 + 713*4096 = 2921635, B = 1682861842, arrivals 210/153. -/
theorem cell11_arrivals :
    iter 210 1682861842 = 1 ∧ iter 153 15145756577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1682861842 ↔ P 15145756577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1682861842 ≠ iter k 15145756577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 713: u = 7331 + 713*8192 = 5848227, B = 3368578834, arrivals 211/89. -/
theorem cell12_arrivals :
    iter 211 3368578834 = 1 ∧ iter 89 30317209505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3368578834 ↔ P 30317209505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 3368578834 = iter 210 30317209505 := by
  decide +kernel
/-- Cell 13 at j = 713: u = 3235 + 713*16384 = 11685027, B = 6730575634, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 6730575634 = 1 ∧ iter 147 60575180705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6730575634 ↔ P 60575180705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 93, value 162632. -/
theorem cell13_meet : iter 93 6730575634 = iter 93 60575180705 := by
  decide +kernel
/-- Cell 14 at j = 713: u = 11427 + 713*32768 = 23375011, B = 13464006418, arrivals 110/213. -/
theorem cell14_arrivals :
    iter 110 13464006418 = 1 ∧ iter 213 121176057761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13464006418 ↔ P 121176057761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13464006418 ≠ iter k 121176057761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 713: u = 27811 + 713*131072 = 93482147, B = 53845716754, arrivals 85/112. -/
theorem cell16_arrivals :
    iter 85 53845716754 = 1 ∧ iter 112 484611450785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53845716754 ↔ P 484611450785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 53845716754 ≠ iter k 484611450785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 713: u = 224419 + 713*262144 = 187133091, B = 107788660498, arrivals 216/216. -/
theorem cell17_arrivals :
    iter 216 107788660498 = 1 ∧ iter 216 970097944481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107788660498 ↔ P 970097944481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 203249. -/
theorem cell17_meet : iter 84 107788660498 = iter 84 970097944481 := by
  decide +kernel
/-- Cell 18 at j = 713: u = 93347 + 713*524288 = 373910691, B = 215372558098, arrivals 190/182. -/
theorem cell18_arrivals :
    iter 190 215372558098 = 1 ∧ iter 182 1938353022881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215372558098 ↔ P 1938353022881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 215372558098 = iter 189 1938353022881 := by
  decide +kernel
/-- Cell 28 at j = 713: u = 409824419 + 713*452984832 = 323388009635, B = 186271493549842, arrivals 119/119. -/
theorem cell28_arrivals :
    iter 119 186271493549842 = 1 ∧ iter 119 1676443441948577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186271493549842 ↔ P 1676443441948577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 18459574508. -/
theorem cell28_meet : iter 45 186271493549842 = iter 45 1676443441948577 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 713: [1, 2, 10, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1643410 ≠ iter k 14790689 ∧
    iter k 3289618 ≠ iter k 29606561 ∧
    iter k 841182994 ≠ iter k 7570646945 ∧
    iter k 1682861842 ≠ iter k 15145756577 ∧
    iter k 13464006418 ≠ iter k 121176057761 ∧
    iter k 53845716754 ≠ iter k 484611450785 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ713
