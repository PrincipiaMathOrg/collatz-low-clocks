set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3407.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3407, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3407 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3407.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3407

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










/-- Cell 0 at j = 3407: u = 0 + 3407*2 = 6814, B = 3924946, arrivals 206/206. -/
theorem cell0_arrivals :
    iter 206 3924946 = 1 ∧ iter 206 35324513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3924946 ↔ P 35324513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 974. -/
theorem cell0_meet : iter 115 3924946 = iter 115 35324513 := by
  decide +kernel
/-- Cell 1 at j = 3407: u = 1 + 3407*4 = 13629, B = 7850386, arrivals 69/161. -/
theorem cell1_arrivals :
    iter 69 7850386 = 1 ∧ iter 161 70653473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7850386 ↔ P 70653473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7850386 = iter 160 70653473 := by
  decide +kernel
/-- Cell 2 at j = 3407: u = 7 + 3407*8 = 27263, B = 15703570, arrivals 59/59. -/
theorem cell2_arrivals :
    iter 59 15703570 = 1 ∧ iter 59 141332129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15703570 ↔ P 141332129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 93269. -/
theorem cell2_meet : iter 28 15703570 = iter 28 141332129 := by
  decide +kernel
/-- Cell 3 at j = 3407: u = 11 + 3407*16 = 54523, B = 31405330, arrivals 60/133. -/
theorem cell3_arrivals :
    iter 60 31405330 = 1 ∧ iter 133 282647969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31405330 ↔ P 282647969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31405330 ≠ iter k 282647969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3407: u = 19 + 3407*32 = 109043, B = 62808850, arrivals 107/126. -/
theorem cell4_arrivals :
    iter 107 62808850 = 1 ∧ iter 126 565279649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62808850 ↔ P 565279649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62808850 ≠ iter k 565279649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3407: u = 3 + 3407*64 = 218051, B = 125597458, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 125597458 = 1 ∧ iter 108 1130377121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125597458 ↔ P 1130377121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 7985. -/
theorem cell5_meet : iter 71 125597458 = iter 71 1130377121 := by
  decide +kernel
/-- Cell 6 at j = 3407: u = 99 + 3407*128 = 436195, B = 251248402, arrivals 193/109. -/
theorem cell6_arrivals :
    iter 193 251248402 = 1 ∧ iter 109 2261235617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251248402 ↔ P 2261235617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 251248402 = iter 192 2261235617 := by
  decide +kernel
/-- Cell 7 at j = 3407: u = 35 + 3407*256 = 872227, B = 502402834, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 502402834 = 1 ∧ iter 110 4521625505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502402834 ↔ P 4521625505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 113168279. -/
theorem cell7_meet : iter 18 502402834 = iter 18 4521625505 := by
  decide +kernel
/-- Cell 8 at j = 3407: u = 419 + 3407*512 = 1744803, B = 1005006610, arrivals 157/111. -/
theorem cell8_arrivals :
    iter 157 1005006610 = 1 ∧ iter 111 9045059489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005006610 ↔ P 9045059489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1005006610 = iter 156 9045059489 := by
  decide +kernel
/-- Cell 9 at j = 3407: u = 675 + 3407*1024 = 3489443, B = 2009919250, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2009919250 = 1 ∧ iter 169 18089273249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2009919250 ↔ P 18089273249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 120867653. -/
theorem cell9_meet : iter 31 2009919250 = iter 31 18089273249 := by
  decide +kernel
/-- Cell 10 at j = 3407: u = 163 + 3407*2048 = 6977699, B = 4019154706, arrivals 216/113. -/
theorem cell10_arrivals :
    iter 216 4019154706 = 1 ∧ iter 113 36172392353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4019154706 ↔ P 36172392353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4019154706 ≠ iter k 36172392353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3407: u = 1187 + 3407*4096 = 13956259, B = 8038805266, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 8038805266 = 1 ∧ iter 171 72349247393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8038805266 ↔ P 72349247393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 938. -/
theorem cell11_meet : iter 153 8038805266 = iter 153 72349247393 := by
  decide +kernel
/-- Cell 12 at j = 3407: u = 7331 + 3407*8192 = 27917475, B = 16080465682, arrivals 80/199. -/
theorem cell12_arrivals :
    iter 80 16080465682 = 1 ∧ iter 199 144724191137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16080465682 ↔ P 144724191137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16080465682 ≠ iter k 144724191137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3407: u = 3235 + 3407*16384 = 55823523, B = 32154349330, arrivals 200/116. -/
theorem cell13_arrivals :
    iter 200 32154349330 = 1 ∧ iter 116 289389143969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32154349330 ↔ P 289389143969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 32154349330 = iter 199 289389143969 := by
  decide +kernel
/-- Cell 14 at j = 3407: u = 11427 + 3407*32768 = 111652003, B = 64311553810, arrivals 174/228. -/
theorem cell14_arrivals :
    iter 174 64311553810 = 1 ∧ iter 228 578803984289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64311553810 ↔ P 578803984289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 64311553810 = iter 227 578803984289 := by
  decide +kernel
/-- Cell 16 at j = 3407: u = 27811 + 3407*131072 = 446590115, B = 257235906322, arrivals 222/176. -/
theorem cell16_arrivals :
    iter 222 257235906322 = 1 ∧ iter 176 2315123156897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257235906322 ↔ P 2315123156897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 257235906322 = iter 221 2315123156897 := by
  decide +kernel
/-- Cell 17 at j = 3407: u = 224419 + 3407*262144 = 893349027, B = 514569039634, arrivals 147/139. -/
theorem cell17_arrivals :
    iter 147 514569039634 = 1 ∧ iter 139 4631121356705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514569039634 ↔ P 4631121356705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 514569039634 = iter 146 4631121356705 := by
  decide +kernel
/-- Cell 18 at j = 3407: u = 93347 + 3407*524288 = 1786342563, B = 1028933316370, arrivals 159/205. -/
theorem cell18_arrivals :
    iter 159 1028933316370 = 1 ∧ iter 205 9260399847329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028933316370 ↔ P 9260399847329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1028933316370 = iter 204 9260399847329 := by
  decide +kernel
/-- Cell 28 at j = 3407: u = 409824419 + 3407*452984832 = 1543729147043, B = 889187988696850, arrivals 205/289. -/
theorem cell28_arrivals :
    iter 205 889187988696850 = 1 ∧ iter 289 8002691898271649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889187988696850 ↔ P 8002691898271649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 288, value 2. -/
theorem cell28_meet : iter 288 889187988696850 = iter 288 8002691898271649 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3407: [3, 4, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31405330 ≠ iter k 282647969 ∧
    iter k 62808850 ≠ iter k 565279649 ∧
    iter k 4019154706 ≠ iter k 36172392353 ∧
    iter k 16080465682 ≠ iter k 144724191137 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3407
