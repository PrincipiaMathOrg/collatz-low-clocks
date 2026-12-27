set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2223.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2223, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2223 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2223.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2223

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










/-- Cell 0 at j = 2223: u = 0 + 2223*2 = 4446, B = 2560978, arrivals 134/77. -/
theorem cell0_arrivals :
    iter 134 2560978 = 1 ∧ iter 77 23048801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2560978 ↔ P 23048801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2560978 ≠ iter k 23048801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2223: u = 1 + 2223*4 = 8893, B = 5122450, arrivals 54/135. -/
theorem cell1_arrivals :
    iter 54 5122450 = 1 ∧ iter 135 46102049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5122450 ↔ P 46102049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5122450 ≠ iter k 46102049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2223: u = 7 + 2223*8 = 17791, B = 10247698, arrivals 255/136. -/
theorem cell2_arrivals :
    iter 255 10247698 = 1 ∧ iter 136 92229281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10247698 ↔ P 92229281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10247698 ≠ iter k 92229281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2223: u = 11 + 2223*16 = 35579, B = 20493586, arrivals 107/80. -/
theorem cell3_arrivals :
    iter 107 20493586 = 1 ∧ iter 80 184442273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20493586 ↔ P 184442273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20493586 ≠ iter k 184442273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2223: u = 19 + 2223*32 = 71155, B = 40985362, arrivals 165/157. -/
theorem cell4_arrivals :
    iter 165 40985362 = 1 ∧ iter 157 368868257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40985362 ↔ P 368868257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 40985362 = iter 164 368868257 := by
  decide +kernel
/-- Cell 5 at j = 2223: u = 3 + 2223*64 = 142275, B = 81950482, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 81950482 = 1 ∧ iter 128 737554337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81950482 ↔ P 737554337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 14784419. -/
theorem cell5_meet : iter 31 81950482 = iter 31 737554337 := by
  decide +kernel
/-- Cell 6 at j = 2223: u = 99 + 2223*128 = 284643, B = 163954450, arrivals 83/110. -/
theorem cell6_arrivals :
    iter 83 163954450 = 1 ∧ iter 110 1475590049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163954450 ↔ P 1475590049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 163954450 ≠ iter k 1475590049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2223: u = 35 + 2223*256 = 569123, B = 327814930, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 327814930 = 1 ∧ iter 141 2950334369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327814930 ↔ P 2950334369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 73841645. -/
theorem cell7_meet : iter 18 327814930 = iter 18 2950334369 := by
  decide +kernel
/-- Cell 8 at j = 2223: u = 419 + 2223*512 = 1138595, B = 655830802, arrivals 112/131. -/
theorem cell8_arrivals :
    iter 112 655830802 = 1 ∧ iter 131 5902477217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655830802 ↔ P 5902477217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 655830802 ≠ iter k 5902477217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2223: u = 675 + 2223*1024 = 2277027, B = 1311567634, arrivals 132/162. -/
theorem cell9_arrivals :
    iter 132 1311567634 = 1 ∧ iter 162 11804108705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1311567634 ↔ P 11804108705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1311567634 = iter 161 11804108705 := by
  decide +kernel
/-- Cell 10 at j = 2223: u = 163 + 2223*2048 = 4552867, B = 2622451474, arrivals 152/152. -/
theorem cell10_arrivals :
    iter 152 2622451474 = 1 ∧ iter 152 23602063265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2622451474 ↔ P 23602063265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 555050. -/
theorem cell10_meet : iter 55 2622451474 = iter 55 23602063265 := by
  decide +kernel
/-- Cell 11 at j = 2223: u = 1187 + 2223*4096 = 9106595, B = 5245398802, arrivals 153/145. -/
theorem cell11_arrivals :
    iter 153 5245398802 = 1 ∧ iter 145 47208589217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5245398802 ↔ P 47208589217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 5245398802 = iter 152 47208589217 := by
  decide +kernel
/-- Cell 12 at j = 2223: u = 7331 + 2223*8192 = 18218147, B = 10493652754, arrivals 165/165. -/
theorem cell12_arrivals :
    iter 165 10493652754 = 1 ∧ iter 165 94442874785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10493652754 ↔ P 94442874785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 3162341. -/
theorem cell12_meet : iter 64 10493652754 = iter 64 94442874785 := by
  decide +kernel
/-- Cell 13 at j = 2223: u = 3235 + 2223*16384 = 36424867, B = 20980723474, arrivals 166/109. -/
theorem cell13_arrivals :
    iter 166 20980723474 = 1 ∧ iter 109 188826511265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20980723474 ↔ P 188826511265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20980723474 ≠ iter k 188826511265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2223: u = 11427 + 2223*32768 = 72854691, B = 41964302098, arrivals 151/202. -/
theorem cell14_arrivals :
    iter 151 41964302098 = 1 ∧ iter 202 377678718881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41964302098 ↔ P 377678718881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41964302098 ≠ iter k 377678718881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2223: u = 27811 + 2223*131072 = 291400867, B = 167846899474, arrivals 215/153. -/
theorem cell16_arrivals :
    iter 215 167846899474 = 1 ∧ iter 153 1510622095265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167846899474 ↔ P 1510622095265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 167846899474 = iter 214 1510622095265 := by
  decide +kernel
/-- Cell 17 at j = 2223: u = 224419 + 2223*262144 = 582970531, B = 335791025938, arrivals 243/170. -/
theorem cell17_arrivals :
    iter 243 335791025938 = 1 ∧ iter 170 3022119233441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335791025938 ↔ P 3022119233441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 335791025938 ≠ iter k 3022119233441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2223: u = 93347 + 2223*524288 = 1165585571, B = 671377288978, arrivals 171/141. -/
theorem cell18_arrivals :
    iter 171 671377288978 = 1 ∧ iter 141 6042395600801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671377288978 ↔ P 6042395600801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 170, value 2. -/
theorem cell18_meet : iter 170 671377288978 = iter 170 6042395600801 := by
  decide +kernel
/-- Cell 28 at j = 2223: u = 409824419 + 2223*452984832 = 1007395105955, B = 580259581030162, arrivals 276/192. -/
theorem cell28_arrivals :
    iter 276 580259581030162 = 1 ∧ iter 192 5222336229271457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580259581030162 ↔ P 5222336229271457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 580259581030162 = iter 275 5222336229271457 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2223: [0, 1, 2, 3, 6, 8, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2560978 ≠ iter k 23048801 ∧
    iter k 5122450 ≠ iter k 46102049 ∧
    iter k 10247698 ≠ iter k 92229281 ∧
    iter k 20493586 ≠ iter k 184442273 ∧
    iter k 163954450 ≠ iter k 1475590049 ∧
    iter k 655830802 ≠ iter k 5902477217 ∧
    iter k 20980723474 ≠ iter k 188826511265 ∧
    iter k 41964302098 ≠ iter k 377678718881 ∧
    iter k 335791025938 ≠ iter k 3022119233441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2223
