set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3157.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3157, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3157 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3157.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3157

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










/-- Cell 0 at j = 3157: u = 0 + 3157*2 = 6314, B = 3636946, arrivals 133/114. -/
theorem cell0_arrivals :
    iter 133 3636946 = 1 ∧ iter 114 32732513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3636946 ↔ P 32732513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3636946 ≠ iter k 32732513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3157: u = 1 + 3157*4 = 12629, B = 7274386, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 7274386 = 1 ∧ iter 80 65469473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7274386 ↔ P 65469473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 61517. -/
theorem cell1_meet : iter 37 7274386 = iter 37 65469473 := by
  decide +kernel
/-- Cell 2 at j = 3157: u = 7 + 3157*8 = 25263, B = 14551570, arrivals 81/116. -/
theorem cell2_arrivals :
    iter 81 14551570 = 1 ∧ iter 116 130964129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14551570 ↔ P 130964129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14551570 ≠ iter k 130964129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3157: u = 11 + 3157*16 = 50523, B = 29101330, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 29101330 = 1 ∧ iter 117 261911969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29101330 ↔ P 261911969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 83153. -/
theorem cell3_meet : iter 56 29101330 = iter 56 261911969 := by
  decide +kernel
/-- Cell 4 at j = 3157: u = 19 + 3157*32 = 101043, B = 58200850, arrivals 83/118. -/
theorem cell4_arrivals :
    iter 83 58200850 = 1 ∧ iter 118 523807649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58200850 ↔ P 523807649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58200850 ≠ iter k 523807649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3157: u = 3 + 3157*64 = 202051, B = 116381458, arrivals 84/84. -/
theorem cell5_arrivals :
    iter 84 116381458 = 1 ∧ iter 84 1047433121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116381458 ↔ P 1047433121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 984188. -/
theorem cell5_meet : iter 37 116381458 = iter 37 1047433121 := by
  decide +kernel
/-- Cell 6 at j = 3157: u = 99 + 3157*128 = 404195, B = 232816402, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 232816402 = 1 ∧ iter 85 2095347617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232816402 ↔ P 2095347617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 6222467. -/
theorem cell6_meet : iter 29 232816402 = iter 29 2095347617 := by
  decide +kernel
/-- Cell 7 at j = 3157: u = 35 + 3157*256 = 808227, B = 465538834, arrivals 86/159. -/
theorem cell7_arrivals :
    iter 86 465538834 = 1 ∧ iter 159 4189849505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465538834 ↔ P 4189849505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 465538834 ≠ iter k 4189849505 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3157: u = 419 + 3157*512 = 1616803, B = 931278610, arrivals 114/87. -/
theorem cell8_arrivals :
    iter 114 931278610 = 1 ∧ iter 87 8381507489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931278610 ↔ P 8381507489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 931278610 ≠ iter k 8381507489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3157: u = 675 + 3157*1024 = 3233443, B = 1862463250, arrivals 199/199. -/
theorem cell9_arrivals :
    iter 199 1862463250 = 1 ∧ iter 199 16762169249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1862463250 ↔ P 16762169249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 39330695. -/
theorem cell9_meet : iter 23 1862463250 = iter 23 16762169249 := by
  decide +kernel
/-- Cell 10 at j = 3157: u = 163 + 3157*2048 = 6465699, B = 3724242706, arrivals 219/219. -/
theorem cell10_arrivals :
    iter 219 3724242706 = 1 ∧ iter 219 33518184353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3724242706 ↔ P 33518184353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 65, value 5050478. -/
theorem cell10_meet : iter 65 3724242706 = iter 65 33518184353 := by
  decide +kernel
/-- Cell 11 at j = 3157: u = 1187 + 3157*4096 = 12932259, B = 7448981266, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7448981266 = 1 ∧ iter 117 67040831393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7448981266 ↔ P 67040831393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 631352. -/
theorem cell11_meet : iter 69 7448981266 = iter 69 67040831393 := by
  decide +kernel
/-- Cell 12 at j = 3157: u = 7331 + 3157*8192 = 25869475, B = 14900817682, arrivals 145/145. -/
theorem cell12_arrivals :
    iter 145 14900817682 = 1 ∧ iter 145 134107359137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14900817682 ↔ P 134107359137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 7096052. -/
theorem cell12_meet : iter 57 14900817682 = iter 57 134107359137 := by
  decide +kernel
/-- Cell 13 at j = 3157: u = 3235 + 3157*16384 = 51727523, B = 29795053330, arrivals 268/268. -/
theorem cell13_arrivals :
    iter 268 29795053330 = 1 ∧ iter 268 268155479969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29795053330 ↔ P 268155479969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 167975876. -/
theorem cell13_meet : iter 36 29795053330 = iter 36 268155479969 := by
  decide +kernel
/-- Cell 14 at j = 3157: u = 11427 + 3157*32768 = 103460003, B = 59592961810, arrivals 120/158. -/
theorem cell14_arrivals :
    iter 120 59592961810 = 1 ∧ iter 158 536336656289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59592961810 ↔ P 536336656289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 59592961810 = iter 157 536336656289 := by
  decide +kernel
/-- Cell 16 at j = 3157: u = 27811 + 3157*131072 = 413822115, B = 238361538322, arrivals 144/160. -/
theorem cell16_arrivals :
    iter 144 238361538322 = 1 ∧ iter 160 2145253844897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238361538322 ↔ P 2145253844897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 159, value 2. -/
theorem cell16_meet : iter 159 238361538322 = iter 159 2145253844897 := by
  decide +kernel
/-- Cell 17 at j = 3157: u = 224419 + 3157*262144 = 827813027, B = 476820303634, arrivals 169/188. -/
theorem cell17_arrivals :
    iter 169 476820303634 = 1 ∧ iter 188 4291382732705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476820303634 ↔ P 4291382732705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 476820303634 ≠ iter k 4291382732705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3157: u = 93347 + 3157*524288 = 1655270563, B = 953435844370, arrivals 227/254. -/
theorem cell18_arrivals :
    iter 227 953435844370 = 1 ∧ iter 254 8580922599329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953435844370 ↔ P 8580922599329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 953435844370 ≠ iter k 8580922599329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3157: u = 409824419 + 3157*452984832 = 1430482939043, B = 823958172888850, arrivals 221/213. -/
theorem cell28_arrivals :
    iter 221 823958172888850 = 1 ∧ iter 213 7415623555999649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823958172888850 ↔ P 7415623555999649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 823958172888850 = iter 220 7415623555999649 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3157: [0, 2, 4, 7, 8, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3636946 ≠ iter k 32732513 ∧
    iter k 14551570 ≠ iter k 130964129 ∧
    iter k 58200850 ≠ iter k 523807649 ∧
    iter k 465538834 ≠ iter k 4189849505 ∧
    iter k 931278610 ≠ iter k 8381507489 ∧
    iter k 476820303634 ≠ iter k 4291382732705 ∧
    iter k 953435844370 ≠ iter k 8580922599329 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3157
