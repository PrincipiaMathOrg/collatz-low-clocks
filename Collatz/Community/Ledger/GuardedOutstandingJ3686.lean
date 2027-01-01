set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3686.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3686, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3686 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3686.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3686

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










/-- Cell 0 at j = 3686: u = 0 + 3686*2 = 7372, B = 4246354, arrivals 76/73. -/
theorem cell0_arrivals :
    iter 76 4246354 = 1 ∧ iter 73 38217185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4246354 ↔ P 38217185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4246354 ≠ iter k 38217185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3686: u = 1 + 3686*4 = 14745, B = 8493202, arrivals 177/101. -/
theorem cell1_arrivals :
    iter 177 8493202 = 1 ∧ iter 101 76438817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8493202 ↔ P 76438817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8493202 = iter 176 76438817 := by
  decide +kernel
/-- Cell 2 at j = 3686: u = 7 + 3686*8 = 29495, B = 16989202, arrivals 105/243. -/
theorem cell2_arrivals :
    iter 105 16989202 = 1 ∧ iter 243 152902817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16989202 ↔ P 152902817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 242, value 2. -/
theorem cell2_meet : iter 242 16989202 = iter 242 152902817 := by
  decide +kernel
/-- Cell 3 at j = 3686: u = 11 + 3686*16 = 58987, B = 33976594, arrivals 114/141. -/
theorem cell3_arrivals :
    iter 114 33976594 = 1 ∧ iter 141 305789345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33976594 ↔ P 305789345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33976594 ≠ iter k 305789345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3686: u = 19 + 3686*32 = 117971, B = 67951378, arrivals 77/226. -/
theorem cell4_arrivals :
    iter 77 67951378 = 1 ∧ iter 226 611562401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67951378 ↔ P 611562401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67951378 ≠ iter k 611562401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3686: u = 3 + 3686*64 = 235907, B = 135882514, arrivals 81/78. -/
theorem cell5_arrivals :
    iter 81 135882514 = 1 ∧ iter 78 1222942625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135882514 ↔ P 1222942625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135882514 ≠ iter k 1222942625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3686: u = 99 + 3686*128 = 471907, B = 271818514, arrivals 247/174. -/
theorem cell6_arrivals :
    iter 247 271818514 = 1 ∧ iter 174 2446366625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271818514 ↔ P 2446366625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 271818514 ≠ iter k 2446366625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3686: u = 35 + 3686*256 = 943651, B = 543543058, arrivals 110/80. -/
theorem cell7_arrivals :
    iter 110 543543058 = 1 ∧ iter 80 4891887521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543543058 ↔ P 4891887521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 543543058 = iter 109 4891887521 := by
  decide +kernel
/-- Cell 8 at j = 3686: u = 419 + 3686*512 = 1887651, B = 1087287058, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1087287058 = 1 ∧ iter 108 9785583521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087287058 ↔ P 9785583521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 73, value 641. -/
theorem cell8_meet : iter 73 1087287058 = iter 73 9785583521 := by
  decide +kernel
/-- Cell 9 at j = 3686: u = 675 + 3686*1024 = 3775139, B = 2174480146, arrivals 231/177. -/
theorem cell9_arrivals :
    iter 231 2174480146 = 1 ∧ iter 177 19570321313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2174480146 ↔ P 19570321313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 230, value 2. -/
theorem cell9_meet : iter 230 2174480146 = iter 230 19570321313 := by
  decide +kernel
/-- Cell 10 at j = 3686: u = 163 + 3686*2048 = 7549091, B = 4348276498, arrivals 86/86. -/
theorem cell10_arrivals :
    iter 86 4348276498 = 1 ∧ iter 86 39134488481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4348276498 ↔ P 39134488481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 3413. -/
theorem cell10_meet : iter 71 4348276498 = iter 71 39134488481 := by
  decide +kernel
/-- Cell 11 at j = 3686: u = 1187 + 3686*4096 = 15099043, B = 8697048850, arrivals 149/187. -/
theorem cell11_arrivals :
    iter 149 8697048850 = 1 ∧ iter 187 78273439649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8697048850 ↔ P 78273439649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8697048850 = iter 186 78273439649 := by
  decide +kernel
/-- Cell 12 at j = 3686: u = 7331 + 3686*8192 = 30203043, B = 17396952850, arrivals 150/253. -/
theorem cell12_arrivals :
    iter 150 17396952850 = 1 ∧ iter 253 156572575649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17396952850 ↔ P 156572575649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17396952850 ≠ iter k 156572575649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3686: u = 3235 + 3686*16384 = 60394659, B = 34787323666, arrivals 89/181. -/
theorem cell13_arrivals :
    iter 89 34787323666 = 1 ∧ iter 181 313085912993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34787323666 ↔ P 313085912993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 34787323666 = iter 180 313085912993 := by
  decide +kernel
/-- Cell 14 at j = 3686: u = 11427 + 3686*32768 = 120794275, B = 69577502482, arrivals 163/152. -/
theorem cell14_arrivals :
    iter 163 69577502482 = 1 ∧ iter 152 626197522337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69577502482 ↔ P 626197522337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69577502482 ≠ iter k 626197522337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3686: u = 27811 + 3686*131072 = 483159203, B = 278299701010, arrivals 165/119. -/
theorem cell16_arrivals :
    iter 165 278299701010 = 1 ∧ iter 119 2504697309089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278299701010 ↔ P 2504697309089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 278299701010 = iter 164 2504697309089 := by
  decide +kernel
/-- Cell 17 at j = 3686: u = 224419 + 3686*262144 = 966487203, B = 556696629010, arrivals 117/185. -/
theorem cell17_arrivals :
    iter 117 556696629010 = 1 ∧ iter 185 5010269661089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556696629010 ↔ P 5010269661089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 556696629010 = iter 184 5010269661089 := by
  decide +kernel
/-- Cell 18 at j = 3686: u = 93347 + 3686*524288 = 1932618915, B = 1113188495122, arrivals 167/175. -/
theorem cell18_arrivals :
    iter 167 1113188495122 = 1 ∧ iter 175 10018696456097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113188495122 ↔ P 10018696456097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1113188495122 = iter 174 10018696456097 := by
  decide +kernel
/-- Cell 28 at j = 3686: u = 409824419 + 3686*452984832 = 1670111915171, B = 961984463138578, arrivals 264/329. -/
theorem cell28_arrivals :
    iter 264 961984463138578 = 1 ∧ iter 329 8657860168247201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961984463138578 ↔ P 8657860168247201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 961984463138578 ≠ iter k 8657860168247201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3686: [0, 3, 4, 5, 6, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4246354 ≠ iter k 38217185 ∧
    iter k 33976594 ≠ iter k 305789345 ∧
    iter k 67951378 ≠ iter k 611562401 ∧
    iter k 135882514 ≠ iter k 1222942625 ∧
    iter k 271818514 ≠ iter k 2446366625 ∧
    iter k 17396952850 ≠ iter k 156572575649 ∧
    iter k 69577502482 ≠ iter k 626197522337 ∧
    iter k 961984463138578 ≠ iter k 8657860168247201 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3686
