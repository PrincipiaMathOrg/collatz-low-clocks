set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3080.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3080, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3080 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3080.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3080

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










/-- Cell 0 at j = 3080: u = 0 + 3080*2 = 6160, B = 3548242, arrivals 98/114. -/
theorem cell0_arrivals :
    iter 98 3548242 = 1 ∧ iter 114 31934177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3548242 ↔ P 31934177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3548242 = iter 113 31934177 := by
  decide +kernel
/-- Cell 1 at j = 3080: u = 1 + 3080*4 = 12321, B = 7096978, arrivals 69/69. -/
theorem cell1_arrivals :
    iter 69 7096978 = 1 ∧ iter 69 63872801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7096978 ↔ P 63872801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 74936. -/
theorem cell1_meet : iter 24 7096978 = iter 24 63872801 := by
  decide +kernel
/-- Cell 2 at j = 3080: u = 7 + 3080*8 = 24647, B = 14196754, arrivals 116/116. -/
theorem cell2_arrivals :
    iter 116 14196754 = 1 ∧ iter 116 127770785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14196754 ↔ P 127770785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 344. -/
theorem cell2_meet : iter 93 14196754 = iter 93 127770785 := by
  decide +kernel
/-- Cell 3 at j = 3080: u = 11 + 3080*16 = 49291, B = 28391698, arrivals 101/174. -/
theorem cell3_arrivals :
    iter 101 28391698 = 1 ∧ iter 174 255525281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28391698 ↔ P 255525281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28391698 ≠ iter k 255525281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3080: u = 19 + 3080*32 = 98579, B = 56781586, arrivals 148/102. -/
theorem cell4_arrivals :
    iter 148 56781586 = 1 ∧ iter 102 511034273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56781586 ↔ P 511034273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56781586 = iter 147 511034273 := by
  decide +kernel
/-- Cell 5 at j = 3080: u = 3 + 3080*64 = 197123, B = 113542930, arrivals 92/149. -/
theorem cell5_arrivals :
    iter 92 113542930 = 1 ∧ iter 149 1021886369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113542930 ↔ P 1021886369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113542930 ≠ iter k 1021886369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3080: u = 99 + 3080*128 = 394339, B = 227139346, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 227139346 = 1 ∧ iter 177 2044254113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227139346 ↔ P 2044254113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 32377259. -/
theorem cell6_meet : iter 25 227139346 = iter 25 2044254113 := by
  decide +kernel
/-- Cell 7 at j = 3080: u = 35 + 3080*256 = 788515, B = 454184722, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 454184722 = 1 ∧ iter 94 4087662497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454184722 ↔ P 4087662497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45469757. -/
theorem cell7_meet : iter 16 454184722 = iter 16 4087662497 := by
  decide +kernel
/-- Cell 8 at j = 3080: u = 419 + 3080*512 = 1577379, B = 908570386, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 908570386 = 1 ∧ iter 114 8177133473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908570386 ↔ P 8177133473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 68219723. -/
theorem cell8_meet : iter 18 908570386 = iter 18 8177133473 := by
  decide +kernel
/-- Cell 9 at j = 3080: u = 675 + 3080*1024 = 3154595, B = 1817046802, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1817046802 = 1 ∧ iter 153 16353421217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1817046802 ↔ P 16353421217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 38371610. -/
theorem cell9_meet : iter 23 1817046802 = iter 23 16353421217 := by
  decide +kernel
/-- Cell 10 at j = 3080: u = 163 + 3080*2048 = 6308003, B = 3633409810, arrivals 192/265. -/
theorem cell10_arrivals :
    iter 192 3633409810 = 1 ∧ iter 265 32700688289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3633409810 ↔ P 32700688289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3633409810 ≠ iter k 32700688289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3080: u = 1187 + 3080*4096 = 12616867, B = 7267315474, arrivals 109/266. -/
theorem cell11_arrivals :
    iter 109 7267315474 = 1 ∧ iter 266 65405839265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7267315474 ↔ P 65405839265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7267315474 ≠ iter k 65405839265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3080: u = 7331 + 3080*8192 = 25238691, B = 14537486098, arrivals 126/183. -/
theorem cell12_arrivals :
    iter 126 14537486098 = 1 ∧ iter 183 130837374881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14537486098 ↔ P 130837374881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14537486098 ≠ iter k 130837374881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3080: u = 3235 + 3080*16384 = 50465955, B = 29068390162, arrivals 195/179. -/
theorem cell13_arrivals :
    iter 195 29068390162 = 1 ∧ iter 179 261615511457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29068390162 ↔ P 261615511457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 29068390162 = iter 194 261615511457 := by
  decide +kernel
/-- Cell 14 at j = 3080: u = 11427 + 3080*32768 = 100936867, B = 58139635474, arrivals 112/223. -/
theorem cell14_arrivals :
    iter 112 58139635474 = 1 ∧ iter 223 523256719265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58139635474 ↔ P 523256719265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58139635474 ≠ iter k 523256719265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3080: u = 27811 + 3080*131072 = 403729571, B = 232548232978, arrivals 198/130. -/
theorem cell16_arrivals :
    iter 198 232548232978 = 1 ∧ iter 130 2092934096801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232548232978 ↔ P 2092934096801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 232548232978 = iter 197 2092934096801 := by
  decide +kernel
/-- Cell 17 at j = 3080: u = 224419 + 3080*262144 = 807627939, B = 465193692946, arrivals 245/245. -/
theorem cell17_arrivals :
    iter 245 465193692946 = 1 ∧ iter 245 4186743236513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465193692946 ↔ P 4186743236513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2576. -/
theorem cell17_meet : iter 178 465193692946 = iter 178 4186743236513 := by
  decide +kernel
/-- Cell 18 at j = 3080: u = 93347 + 3080*524288 = 1614900387, B = 930182622994, arrivals 116/116. -/
theorem cell18_arrivals :
    iter 116 930182622994 = 1 ∧ iter 116 8371643606945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930182622994 ↔ P 8371643606945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 54626042. -/
theorem cell18_meet : iter 41 930182622994 = iter 41 8371643606945 := by
  decide +kernel
/-- Cell 28 at j = 3080: u = 409824419 + 3080*452984832 = 1395603106979, B = 803867389619986, arrivals 137/137. -/
theorem cell28_arrivals :
    iter 137 803867389619986 = 1 ∧ iter 137 7234806506579873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803867389619986 ↔ P 7234806506579873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 1400335985. -/
theorem cell28_meet : iter 54 803867389619986 = iter 54 7234806506579873 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3080: [3, 5, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28391698 ≠ iter k 255525281 ∧
    iter k 113542930 ≠ iter k 1021886369 ∧
    iter k 3633409810 ≠ iter k 32700688289 ∧
    iter k 7267315474 ≠ iter k 65405839265 ∧
    iter k 14537486098 ≠ iter k 130837374881 ∧
    iter k 58139635474 ≠ iter k 523256719265 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3080
