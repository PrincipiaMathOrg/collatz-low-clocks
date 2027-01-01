set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 788.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 788, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 788 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 788.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ788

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










/-- Cell 0 at j = 788: u = 0 + 788*2 = 1576, B = 907858, arrivals 123/112. -/
theorem cell0_arrivals :
    iter 123 907858 = 1 ∧ iter 112 8170721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907858 ↔ P 8170721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 907858 ≠ iter k 8170721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 788: u = 1 + 788*4 = 3153, B = 1816210, arrivals 105/151. -/
theorem cell1_arrivals :
    iter 105 1816210 = 1 ∧ iter 151 16345889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1816210 ↔ P 16345889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 1816210 = iter 150 16345889 := by
  decide +kernel
/-- Cell 2 at j = 788: u = 7 + 788*8 = 6311, B = 3635218, arrivals 128/106. -/
theorem cell2_arrivals :
    iter 128 3635218 = 1 ∧ iter 106 32716961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3635218 ↔ P 32716961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 3635218 = iter 127 32716961 := by
  decide +kernel
/-- Cell 3 at j = 788: u = 11 + 788*16 = 12619, B = 7268626, arrivals 199/107. -/
theorem cell3_arrivals :
    iter 199 7268626 = 1 ∧ iter 107 65417633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7268626 ↔ P 65417633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 198, value 2. -/
theorem cell3_meet : iter 198 7268626 = iter 198 65417633 := by
  decide +kernel
/-- Cell 4 at j = 788: u = 19 + 788*32 = 25235, B = 14535442, arrivals 108/116. -/
theorem cell4_arrivals :
    iter 108 14535442 = 1 ∧ iter 116 130818977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14535442 ↔ P 130818977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 14535442 = iter 115 130818977 := by
  decide +kernel
/-- Cell 5 at j = 788: u = 3 + 788*64 = 50435, B = 29050642, arrivals 155/109. -/
theorem cell5_arrivals :
    iter 155 29050642 = 1 ∧ iter 109 261455777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29050642 ↔ P 261455777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 29050642 = iter 154 261455777 := by
  decide +kernel
/-- Cell 6 at j = 788: u = 99 + 788*128 = 100963, B = 58154770, arrivals 99/156. -/
theorem cell6_arrivals :
    iter 99 58154770 = 1 ∧ iter 156 523392929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58154770 ↔ P 523392929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 58154770 ≠ iter k 523392929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 788: u = 35 + 788*256 = 201763, B = 116215570, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 116215570 = 1 ∧ iter 130 1045940129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116215570 ↔ P 1045940129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11634680. -/
theorem cell7_meet : iter 16 116215570 = iter 16 1045940129 := by
  decide +kernel
/-- Cell 8 at j = 788: u = 419 + 788*512 = 403875, B = 232632082, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 232632082 = 1 ∧ iter 112 2093688737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232632082 ↔ P 2093688737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 17291. -/
theorem cell8_meet : iter 47 232632082 = iter 47 2093688737 := by
  decide +kernel
/-- Cell 9 at j = 788: u = 675 + 788*1024 = 807587, B = 465170194, arrivals 219/219. -/
theorem cell9_arrivals :
    iter 219 465170194 = 1 ∧ iter 219 4186531745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465170194 ↔ P 4186531745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 55946558. -/
theorem cell9_meet : iter 30 465170194 = iter 30 4186531745 := by
  decide +kernel
/-- Cell 10 at j = 788: u = 163 + 788*2048 = 1613987, B = 929656594, arrivals 152/122. -/
theorem cell10_arrivals :
    iter 152 929656594 = 1 ∧ iter 122 8366909345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929656594 ↔ P 8366909345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 929656594 = iter 151 8366909345 := by
  decide +kernel
/-- Cell 11 at j = 788: u = 1187 + 788*4096 = 3228835, B = 1859809042, arrivals 226/226. -/
theorem cell11_arrivals :
    iter 226 1859809042 = 1 ∧ iter 226 16738281377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1859809042 ↔ P 16738281377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 2761499. -/
theorem cell11_meet : iter 30 1859809042 = iter 30 16738281377 := by
  decide +kernel
/-- Cell 12 at j = 788: u = 7331 + 788*8192 = 6462627, B = 3722473234, arrivals 124/138. -/
theorem cell12_arrivals :
    iter 124 3722473234 = 1 ∧ iter 138 33502259105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3722473234 ↔ P 33502259105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 3722473234 = iter 137 33502259105 := by
  decide +kernel
/-- Cell 13 at j = 788: u = 3235 + 788*16384 = 12913827, B = 7438364434, arrivals 228/228. -/
theorem cell13_arrivals :
    iter 228 7438364434 = 1 ∧ iter 228 66945279905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7438364434 ↔ P 66945279905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 35865686. -/
theorem cell13_meet : iter 60 7438364434 = iter 60 66945279905 := by
  decide +kernel
/-- Cell 14 at j = 788: u = 11427 + 788*32768 = 25832611, B = 14879584018, arrivals 156/172. -/
theorem cell14_arrivals :
    iter 156 14879584018 = 1 ∧ iter 172 133916256161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14879584018 ↔ P 133916256161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 14879584018 = iter 171 133916256161 := by
  decide +kernel
/-- Cell 16 at j = 788: u = 27811 + 788*131072 = 103312547, B = 59508027154, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 59508027154 = 1 ∧ iter 147 535572244385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59508027154 ↔ P 535572244385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 31452095. -/
theorem cell16_meet : iter 41 59508027154 = iter 41 535572244385 := by
  decide +kernel
/-- Cell 17 at j = 788: u = 224419 + 788*262144 = 206793891, B = 119113281298, arrivals 121/148. -/
theorem cell17_arrivals :
    iter 121 119113281298 = 1 ∧ iter 148 1072019531681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119113281298 ↔ P 1072019531681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 119113281298 ≠ iter k 1072019531681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 788: u = 93347 + 788*524288 = 413232291, B = 238021799698, arrivals 130/160. -/
theorem cell18_arrivals :
    iter 130 238021799698 = 1 ∧ iter 160 2142196197281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238021799698 ↔ P 2142196197281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 238021799698 = iter 159 2142196197281 := by
  decide +kernel
/-- Cell 28 at j = 788: u = 409824419 + 788*452984832 = 357361872035, B = 205840438292242, arrivals 230/233. -/
theorem cell28_arrivals :
    iter 230 205840438292242 = 1 ∧ iter 233 1852563944630177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205840438292242 ↔ P 1852563944630177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 205840438292242 ≠ iter k 1852563944630177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 788: [0, 6, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 907858 ≠ iter k 8170721 ∧
    iter k 58154770 ≠ iter k 523392929 ∧
    iter k 119113281298 ≠ iter k 1072019531681 ∧
    iter k 205840438292242 ≠ iter k 1852563944630177 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ788
