set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3634.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3634, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3634 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3634.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3634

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










/-- Cell 0 at j = 3634: u = 0 + 3634*2 = 7268, B = 4186450, arrivals 149/195. -/
theorem cell0_arrivals :
    iter 149 4186450 = 1 ∧ iter 195 37678049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4186450 ↔ P 37678049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4186450 = iter 194 37678049 := by
  decide +kernel
/-- Cell 1 at j = 3634: u = 1 + 3634*4 = 14537, B = 8373394, arrivals 150/93. -/
theorem cell1_arrivals :
    iter 150 8373394 = 1 ∧ iter 93 75360545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8373394 ↔ P 75360545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8373394 ≠ iter k 75360545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3634: u = 7 + 3634*8 = 29079, B = 16749586, arrivals 59/159. -/
theorem cell2_arrivals :
    iter 59 16749586 = 1 ∧ iter 159 150746273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16749586 ↔ P 150746273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 16749586 = iter 158 150746273 := by
  decide +kernel
/-- Cell 3 at j = 3634: u = 11 + 3634*16 = 58155, B = 33497362, arrivals 95/179. -/
theorem cell3_arrivals :
    iter 95 33497362 = 1 ∧ iter 179 301476257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33497362 ↔ P 301476257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 33497362 = iter 178 301476257 := by
  decide +kernel
/-- Cell 4 at j = 3634: u = 19 + 3634*32 = 116307, B = 66992914, arrivals 61/126. -/
theorem cell4_arrivals :
    iter 61 66992914 = 1 ∧ iter 126 602936225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66992914 ↔ P 602936225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66992914 ≠ iter k 602936225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3634: u = 3 + 3634*64 = 232579, B = 133965586, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 133965586 = 1 ∧ iter 154 1205690273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133965586 ↔ P 1205690273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 76, value 2396. -/
theorem cell5_meet : iter 76 133965586 = iter 76 1205690273 := by
  decide +kernel
/-- Cell 6 at j = 3634: u = 99 + 3634*128 = 465251, B = 267984658, arrivals 163/201. -/
theorem cell6_arrivals :
    iter 163 267984658 = 1 ∧ iter 201 2411861921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267984658 ↔ P 2411861921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 267984658 = iter 200 2411861921 := by
  decide +kernel
/-- Cell 7 at j = 3634: u = 35 + 3634*256 = 930339, B = 535875346, arrivals 126/137. -/
theorem cell7_arrivals :
    iter 126 535875346 = 1 ∧ iter 137 4822878113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535875346 ↔ P 4822878113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 535875346 ≠ iter k 4822878113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3634: u = 419 + 3634*512 = 1861027, B = 1071951634, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1071951634 = 1 ∧ iter 165 9647564705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071951634 ↔ P 9647564705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 181096094. -/
theorem cell8_meet : iter 20 1071951634 = iter 20 9647564705 := by
  decide +kernel
/-- Cell 9 at j = 3634: u = 675 + 3634*1024 = 3721891, B = 2143809298, arrivals 101/166. -/
theorem cell9_arrivals :
    iter 101 2143809298 = 1 ∧ iter 166 19294283681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2143809298 ↔ P 19294283681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2143809298 ≠ iter k 19294283681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3634: u = 163 + 3634*2048 = 7442595, B = 4286934802, arrivals 140/83. -/
theorem cell10_arrivals :
    iter 140 4286934802 = 1 ∧ iter 83 38582413217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4286934802 ↔ P 38582413217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4286934802 ≠ iter k 38582413217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3634: u = 1187 + 3634*4096 = 14886051, B = 8574365458, arrivals 160/179. -/
theorem cell11_arrivals :
    iter 160 8574365458 = 1 ∧ iter 179 77169289121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8574365458 ↔ P 77169289121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8574365458 ≠ iter k 77169289121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3634: u = 7331 + 3634*8192 = 29777059, B = 17151586066, arrivals 104/104. -/
theorem cell12_arrivals :
    iter 104 17151586066 = 1 ∧ iter 104 154364274593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17151586066 ↔ P 154364274593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 32231891. -/
theorem cell12_meet : iter 36 17151586066 = iter 36 154364274593 := by
  decide +kernel
/-- Cell 13 at j = 3634: u = 3235 + 3634*16384 = 59542691, B = 34296590098, arrivals 108/135. -/
theorem cell13_arrivals :
    iter 108 34296590098 = 1 ∧ iter 135 308669310881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34296590098 ↔ P 308669310881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34296590098 ≠ iter k 308669310881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3634: u = 11427 + 3634*32768 = 119090339, B = 68596035346, arrivals 182/163. -/
theorem cell14_arrivals :
    iter 182 68596035346 = 1 ∧ iter 163 617364318113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68596035346 ↔ P 617364318113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68596035346 ≠ iter k 617364318113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3634: u = 27811 + 3634*131072 = 476343459, B = 274373832466, arrivals 108/192. -/
theorem cell16_arrivals :
    iter 108 274373832466 = 1 ∧ iter 192 2469364492193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274373832466 ↔ P 2469364492193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 274373832466 = iter 191 2469364492193 := by
  decide +kernel
/-- Cell 17 at j = 3634: u = 224419 + 3634*262144 = 952855715, B = 548844891922, arrivals 296/147. -/
theorem cell17_arrivals :
    iter 296 548844891922 = 1 ∧ iter 147 4939604027297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548844891922 ↔ P 4939604027297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 548844891922 ≠ iter k 4939604027297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3634: u = 93347 + 3634*524288 = 1905355939, B = 1097485020946, arrivals 140/113. -/
theorem cell18_arrivals :
    iter 140 1097485020946 = 1 ∧ iter 113 9877365188513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097485020946 ↔ P 9877365188513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1097485020946 ≠ iter k 9877365188513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3634: u = 409824419 + 3634*452984832 = 1646556703907, B = 948416661450514, arrivals 237/229. -/
theorem cell28_arrivals :
    iter 237 948416661450514 = 1 ∧ iter 229 8535749953054625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948416661450514 ↔ P 8535749953054625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 948416661450514 = iter 236 8535749953054625 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3634: [1, 4, 7, 9, 10, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8373394 ≠ iter k 75360545 ∧
    iter k 66992914 ≠ iter k 602936225 ∧
    iter k 535875346 ≠ iter k 4822878113 ∧
    iter k 2143809298 ≠ iter k 19294283681 ∧
    iter k 4286934802 ≠ iter k 38582413217 ∧
    iter k 8574365458 ≠ iter k 77169289121 ∧
    iter k 34296590098 ≠ iter k 308669310881 ∧
    iter k 68596035346 ≠ iter k 617364318113 ∧
    iter k 548844891922 ≠ iter k 4939604027297 ∧
    iter k 1097485020946 ≠ iter k 9877365188513 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3634
