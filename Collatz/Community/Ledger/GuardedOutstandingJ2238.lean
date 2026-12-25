set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2238.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2238, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2238 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2238.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2238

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










/-- Cell 0 at j = 2238: u = 0 + 2238*2 = 4476, B = 2578258, arrivals 69/85. -/
theorem cell0_arrivals :
    iter 69 2578258 = 1 ∧ iter 85 23204321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2578258 ↔ P 23204321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 2578258 = iter 84 23204321 := by
  decide +kernel
/-- Cell 1 at j = 2238: u = 1 + 2238*4 = 8953, B = 5157010, arrivals 78/86. -/
theorem cell1_arrivals :
    iter 78 5157010 = 1 ∧ iter 86 46413089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5157010 ↔ P 46413089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 5157010 = iter 85 46413089 := by
  decide +kernel
/-- Cell 2 at j = 2238: u = 7 + 2238*8 = 17911, B = 10316818, arrivals 144/106. -/
theorem cell2_arrivals :
    iter 144 10316818 = 1 ∧ iter 106 92851361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10316818 ↔ P 92851361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10316818 = iter 143 92851361 := by
  decide +kernel
/-- Cell 3 at j = 2238: u = 11 + 2238*16 = 35819, B = 20631826, arrivals 88/126. -/
theorem cell3_arrivals :
    iter 88 20631826 = 1 ∧ iter 126 185686433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20631826 ↔ P 185686433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20631826 = iter 125 185686433 := by
  decide +kernel
/-- Cell 4 at j = 2238: u = 19 + 2238*32 = 71635, B = 41261842, arrivals 89/146. -/
theorem cell4_arrivals :
    iter 89 41261842 = 1 ∧ iter 146 371356577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41261842 ↔ P 371356577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41261842 ≠ iter k 371356577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2238: u = 3 + 2238*64 = 143235, B = 82503442, arrivals 147/147. -/
theorem cell5_arrivals :
    iter 147 82503442 = 1 ∧ iter 147 742530977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82503442 ↔ P 742530977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 36794. -/
theorem cell5_meet : iter 46 82503442 = iter 46 742530977 := by
  decide +kernel
/-- Cell 6 at j = 2238: u = 99 + 2238*128 = 286563, B = 165060370, arrivals 83/94. -/
theorem cell6_arrivals :
    iter 83 165060370 = 1 ∧ iter 94 1485543329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165060370 ↔ P 1485543329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 165060370 ≠ iter k 1485543329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2238: u = 35 + 2238*256 = 572963, B = 330026770, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 330026770 = 1 ∧ iter 141 2970240929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330026770 ↔ P 2970240929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 2613512. -/
theorem cell7_meet : iter 26 330026770 = iter 26 2970240929 := by
  decide +kernel
/-- Cell 8 at j = 2238: u = 419 + 2238*512 = 1146275, B = 660254482, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 660254482 = 1 ∧ iter 169 5942290337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660254482 ↔ P 5942290337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 74362502. -/
theorem cell8_meet : iter 19 660254482 = iter 19 5942290337 := by
  decide +kernel
/-- Cell 9 at j = 2238: u = 675 + 2238*1024 = 2292387, B = 1320414994, arrivals 143/197. -/
theorem cell9_arrivals :
    iter 143 1320414994 = 1 ∧ iter 197 11883734945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1320414994 ↔ P 11883734945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 196, value 2. -/
theorem cell9_meet : iter 196 1320414994 = iter 196 11883734945 := by
  decide +kernel
/-- Cell 10 at j = 2238: u = 163 + 2238*2048 = 4583587, B = 2640146194, arrivals 133/190. -/
theorem cell10_arrivals :
    iter 133 2640146194 = 1 ∧ iter 190 23761315745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2640146194 ↔ P 23761315745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2640146194 ≠ iter k 23761315745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2238: u = 1187 + 2238*4096 = 9168035, B = 5280788242, arrivals 191/145. -/
theorem cell11_arrivals :
    iter 191 5280788242 = 1 ∧ iter 145 47527094177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5280788242 ↔ P 47527094177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5280788242 = iter 190 47527094177 := by
  decide +kernel
/-- Cell 12 at j = 2238: u = 7331 + 2238*8192 = 18341027, B = 10564431634, arrivals 211/116. -/
theorem cell12_arrivals :
    iter 211 10564431634 = 1 ∧ iter 116 95079884705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10564431634 ↔ P 95079884705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10564431634 ≠ iter k 95079884705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2238: u = 3235 + 2238*16384 = 36670627, B = 21122281234, arrivals 212/147. -/
theorem cell13_arrivals :
    iter 212 21122281234 = 1 ∧ iter 147 190100531105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21122281234 ↔ P 190100531105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21122281234 ≠ iter k 190100531105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2238: u = 11427 + 2238*32768 = 73346211, B = 42247417618, arrivals 137/148. -/
theorem cell14_arrivals :
    iter 137 42247417618 = 1 ∧ iter 148 380226758561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42247417618 ↔ P 380226758561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42247417618 ≠ iter k 380226758561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2238: u = 27811 + 2238*131072 = 293366947, B = 168979361554, arrivals 204/196. -/
theorem cell16_arrivals :
    iter 204 168979361554 = 1 ∧ iter 196 1520814253985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168979361554 ↔ P 1520814253985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 168979361554 = iter 203 1520814253985 := by
  decide +kernel
/-- Cell 17 at j = 2238: u = 224419 + 2238*262144 = 586902691, B = 338055950098, arrivals 94/121. -/
theorem cell17_arrivals :
    iter 94 338055950098 = 1 ∧ iter 121 3042503550881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338055950098 ↔ P 3042503550881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 338055950098 ≠ iter k 3042503550881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2238: u = 93347 + 2238*524288 = 1173449891, B = 675907137298, arrivals 198/290. -/
theorem cell18_arrivals :
    iter 198 675907137298 = 1 ∧ iter 290 6083164235681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675907137298 ↔ P 6083164235681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 289, value 2. -/
theorem cell18_meet : iter 289 675907137298 = iter 289 6083164235681 := by
  decide +kernel
/-- Cell 28 at j = 2238: u = 409824419 + 2238*452984832 = 1014189878435, B = 584173369978642, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 584173369978642 = 1 ∧ iter 211 5257560329807777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584173369978642 ↔ P 5257560329807777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 1361441. -/
theorem cell28_meet : iter 100 584173369978642 = iter 100 5257560329807777 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2238: [4, 6, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 41261842 ≠ iter k 371356577 ∧
    iter k 165060370 ≠ iter k 1485543329 ∧
    iter k 2640146194 ≠ iter k 23761315745 ∧
    iter k 10564431634 ≠ iter k 95079884705 ∧
    iter k 21122281234 ≠ iter k 190100531105 ∧
    iter k 42247417618 ≠ iter k 380226758561 ∧
    iter k 338055950098 ≠ iter k 3042503550881 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2238
