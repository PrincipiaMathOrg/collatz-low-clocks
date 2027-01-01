set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3108.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3108, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3108 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3108.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3108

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










/-- Cell 0 at j = 3108: u = 0 + 3108*2 = 6216, B = 3580498, arrivals 125/106. -/
theorem cell0_arrivals :
    iter 125 3580498 = 1 ∧ iter 106 32224481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3580498 ↔ P 32224481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3580498 ≠ iter k 32224481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3108: u = 1 + 3108*4 = 12433, B = 7161490, arrivals 50/145. -/
theorem cell1_arrivals :
    iter 50 7161490 = 1 ∧ iter 145 64453409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7161490 ↔ P 64453409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7161490 ≠ iter k 64453409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3108: u = 7 + 3108*8 = 24871, B = 14325778, arrivals 70/211. -/
theorem cell2_arrivals :
    iter 70 14325778 = 1 ∧ iter 211 128932001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14325778 ↔ P 128932001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14325778 ≠ iter k 128932001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3108: u = 11 + 3108*16 = 49739, B = 28649746, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 28649746 = 1 ∧ iter 174 257847713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28649746 ↔ P 257847713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 11788031. -/
theorem cell3_meet : iter 52 28649746 = iter 52 257847713 := by
  decide +kernel
/-- Cell 4 at j = 3108: u = 19 + 3108*32 = 99475, B = 57297682, arrivals 259/75. -/
theorem cell4_arrivals :
    iter 259 57297682 = 1 ∧ iter 75 515679137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57297682 ↔ P 515679137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 258, value 2. -/
theorem cell4_meet : iter 258 57297682 = iter 258 515679137 := by
  decide +kernel
/-- Cell 5 at j = 3108: u = 3 + 3108*64 = 198915, B = 114575122, arrivals 103/100. -/
theorem cell5_arrivals :
    iter 103 114575122 = 1 ∧ iter 100 1031176097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114575122 ↔ P 1031176097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114575122 ≠ iter k 1031176097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3108: u = 99 + 3108*128 = 397923, B = 229203730, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 229203730 = 1 ∧ iter 77 2062833569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229203730 ↔ P 2062833569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 5168738. -/
theorem cell6_meet : iter 34 229203730 = iter 34 2062833569 := by
  decide +kernel
/-- Cell 7 at j = 3108: u = 35 + 3108*256 = 795683, B = 458313490, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 458313490 = 1 ∧ iter 78 4124821409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458313490 ↔ P 4124821409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45883100. -/
theorem cell7_meet : iter 16 458313490 = iter 16 4124821409 := by
  decide +kernel
/-- Cell 8 at j = 3108: u = 419 + 3108*512 = 1591715, B = 916827922, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 916827922 = 1 ∧ iter 179 8251451297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916827922 ↔ P 8251451297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 2584406. -/
theorem cell8_meet : iter 37 916827922 = iter 37 8251451297 := by
  decide +kernel
/-- Cell 9 at j = 3108: u = 675 + 3108*1024 = 3183267, B = 1833561874, arrivals 80/161. -/
theorem cell9_arrivals :
    iter 80 1833561874 = 1 ∧ iter 161 16502056865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1833561874 ↔ P 16502056865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1833561874 ≠ iter k 16502056865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3108: u = 163 + 3108*2048 = 6365347, B = 3666439954, arrivals 135/116. -/
theorem cell10_arrivals :
    iter 135 3666439954 = 1 ∧ iter 116 32997959585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3666439954 ↔ P 32997959585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3666439954 ≠ iter k 32997959585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3108: u = 1187 + 3108*4096 = 12731555, B = 7333375762, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 7333375762 = 1 ∧ iter 109 66000381857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7333375762 ↔ P 66000381857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 116147297. -/
theorem cell11_meet : iter 25 7333375762 = iter 25 66000381857 := by
  decide +kernel
/-- Cell 12 at j = 3108: u = 7331 + 3108*8192 = 25468067, B = 14669606674, arrivals 183/110. -/
theorem cell12_arrivals :
    iter 183 14669606674 = 1 ∧ iter 110 132026460065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14669606674 ↔ P 132026460065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14669606674 ≠ iter k 132026460065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3108: u = 3235 + 3108*16384 = 50924707, B = 29332631314, arrivals 165/268. -/
theorem cell13_arrivals :
    iter 165 29332631314 = 1 ∧ iter 268 263993681825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29332631314 ↔ P 263993681825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29332631314 ≠ iter k 263993681825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3108: u = 11427 + 3108*32768 = 101854371, B = 58668117778, arrivals 158/223. -/
theorem cell14_arrivals :
    iter 158 58668117778 = 1 ∧ iter 223 528013060001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58668117778 ↔ P 528013060001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58668117778 ≠ iter k 528013060001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3108: u = 27811 + 3108*131072 = 407399587, B = 234662162194, arrivals 122/206. -/
theorem cell16_arrivals :
    iter 122 234662162194 = 1 ∧ iter 206 2111959459745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234662162194 ↔ P 2111959459745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 234662162194 = iter 205 2111959459745 := by
  decide +kernel
/-- Cell 17 at j = 3108: u = 224419 + 3108*262144 = 814967971, B = 469421551378, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 469421551378 = 1 ∧ iter 169 4224793962401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469421551378 ↔ P 4224793962401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 66, value 3929546. -/
theorem cell17_meet : iter 66 469421551378 = iter 66 4224793962401 := by
  decide +kernel
/-- Cell 18 at j = 3108: u = 93347 + 3108*524288 = 1629580451, B = 938638339858, arrivals 227/151. -/
theorem cell18_arrivals :
    iter 227 938638339858 = 1 ∧ iter 151 8447745058721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938638339858 ↔ P 8447745058721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 938638339858 = iter 226 8447745058721 := by
  decide +kernel
/-- Cell 28 at j = 3108: u = 409824419 + 3108*452984832 = 1408286682275, B = 811173128990482, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 811173128990482 = 1 ∧ iter 205 7300558160914337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811173128990482 ↔ P 7300558160914337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 123, value 3233702. -/
theorem cell28_meet : iter 123 811173128990482 = iter 123 7300558160914337 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3108: [0, 1, 2, 5, 9, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3580498 ≠ iter k 32224481 ∧
    iter k 7161490 ≠ iter k 64453409 ∧
    iter k 14325778 ≠ iter k 128932001 ∧
    iter k 114575122 ≠ iter k 1031176097 ∧
    iter k 1833561874 ≠ iter k 16502056865 ∧
    iter k 3666439954 ≠ iter k 32997959585 ∧
    iter k 14669606674 ≠ iter k 132026460065 ∧
    iter k 29332631314 ≠ iter k 263993681825 ∧
    iter k 58668117778 ≠ iter k 528013060001 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3108
