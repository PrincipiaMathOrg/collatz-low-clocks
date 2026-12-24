set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1057.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1057, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1057 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1057.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1057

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










/-- Cell 0 at j = 1057: u = 0 + 1057*2 = 2114, B = 1217746, arrivals 133/114. -/
theorem cell0_arrivals :
    iter 133 1217746 = 1 ∧ iter 114 10959713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217746 ↔ P 10959713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1217746 ≠ iter k 10959713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1057: u = 1 + 1057*4 = 4229, B = 2435986, arrivals 50/96. -/
theorem cell1_arrivals :
    iter 50 2435986 = 1 ∧ iter 96 21923873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2435986 ↔ P 21923873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2435986 = iter 95 21923873 := by
  decide +kernel
/-- Cell 2 at j = 1057: u = 7 + 1057*8 = 8463, B = 4874770, arrivals 78/173. -/
theorem cell2_arrivals :
    iter 78 4874770 = 1 ∧ iter 173 43872929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4874770 ↔ P 43872929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4874770 ≠ iter k 43872929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1057: u = 11 + 1057*16 = 16923, B = 9747730, arrivals 79/98. -/
theorem cell3_arrivals :
    iter 79 9747730 = 1 ∧ iter 98 87729569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9747730 ↔ P 87729569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9747730 ≠ iter k 87729569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1057: u = 19 + 1057*32 = 33843, B = 19493650, arrivals 102/110. -/
theorem cell4_arrivals :
    iter 102 19493650 = 1 ∧ iter 110 175442849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19493650 ↔ P 175442849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 19493650 = iter 109 175442849 := by
  decide +kernel
/-- Cell 5 at j = 1057: u = 3 + 1057*64 = 67651, B = 38967058, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 38967058 = 1 ∧ iter 119 350703521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38967058 ↔ P 350703521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 375779. -/
theorem cell5_meet : iter 59 38967058 = iter 59 350703521 := by
  decide +kernel
/-- Cell 6 at j = 1057: u = 99 + 1057*128 = 135395, B = 77987602, arrivals 104/150. -/
theorem cell6_arrivals :
    iter 104 77987602 = 1 ∧ iter 150 701888417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77987602 ↔ P 701888417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 77987602 = iter 149 701888417 := by
  decide +kernel
/-- Cell 7 at j = 1057: u = 35 + 1057*256 = 270627, B = 155881234, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 155881234 = 1 ∧ iter 140 1402931105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155881234 ↔ P 1402931105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 23408588. -/
theorem cell7_meet : iter 17 155881234 = iter 17 1402931105 := by
  decide +kernel
/-- Cell 8 at j = 1057: u = 419 + 1057*512 = 541603, B = 311963410, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 311963410 = 1 ∧ iter 87 2807670689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311963410 ↔ P 2807670689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 39527453. -/
theorem cell8_meet : iter 22 311963410 = iter 22 2807670689 := by
  decide +kernel
/-- Cell 9 at j = 1057: u = 675 + 1057*1024 = 1083043, B = 623832850, arrivals 107/180. -/
theorem cell9_arrivals :
    iter 107 623832850 = 1 ∧ iter 180 5614495649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623832850 ↔ P 5614495649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 623832850 ≠ iter k 5614495649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1057: u = 163 + 1057*2048 = 2164899, B = 1246981906, arrivals 143/138. -/
theorem cell10_arrivals :
    iter 143 1246981906 = 1 ∧ iter 138 11222837153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246981906 ↔ P 11222837153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1246981906 ≠ iter k 11222837153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1057: u = 1187 + 1057*4096 = 4330659, B = 2494459666, arrivals 136/125. -/
theorem cell11_arrivals :
    iter 136 2494459666 = 1 ∧ iter 125 22450136993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2494459666 ↔ P 22450136993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2494459666 ≠ iter k 22450136993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1057: u = 7331 + 1057*8192 = 8666275, B = 4991774482, arrivals 88/194. -/
theorem cell12_arrivals :
    iter 88 4991774482 = 1 ∧ iter 194 44925970337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4991774482 ↔ P 44925970337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 4991774482 = iter 193 44925970337 := by
  decide +kernel
/-- Cell 13 at j = 1057: u = 3235 + 1057*16384 = 17321123, B = 9976966930, arrivals 230/157. -/
theorem cell13_arrivals :
    iter 230 9976966930 = 1 ∧ iter 157 89792702369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9976966930 ↔ P 89792702369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9976966930 ≠ iter k 89792702369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1057: u = 11427 + 1057*32768 = 34647203, B = 19956789010, arrivals 93/109. -/
theorem cell14_arrivals :
    iter 93 19956789010 = 1 ∧ iter 109 179611101089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19956789010 ↔ P 179611101089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 2. -/
theorem cell14_meet : iter 108 19956789010 = iter 108 179611101089 := by
  decide +kernel
/-- Cell 16 at j = 1057: u = 27811 + 1057*131072 = 138570915, B = 79816847122, arrivals 130/111. -/
theorem cell16_arrivals :
    iter 130 79816847122 = 1 ∧ iter 111 718351624097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79816847122 ↔ P 718351624097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 79816847122 ≠ iter k 718351624097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1057: u = 224419 + 1057*262144 = 277310627, B = 159730921234, arrivals 150/115. -/
theorem cell17_arrivals :
    iter 150 159730921234 = 1 ∧ iter 115 1437578291105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159730921234 ↔ P 1437578291105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 159730921234 ≠ iter k 1437578291105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1057: u = 93347 + 1057*524288 = 554265763, B = 319257079570, arrivals 162/132. -/
theorem cell18_arrivals :
    iter 162 319257079570 = 1 ∧ iter 132 2873313716129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319257079570 ↔ P 2873313716129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 319257079570 = iter 161 2873313716129 := by
  decide +kernel
/-- Cell 28 at j = 1057: u = 409824419 + 1057*452984832 = 479214791843, B = 276027720101650, arrivals 221/240. -/
theorem cell28_arrivals :
    iter 221 276027720101650 = 1 ∧ iter 240 2484249480914849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276027720101650 ↔ P 2484249480914849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 276027720101650 ≠ iter k 2484249480914849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1057: [0, 2, 3, 9, 10, 11, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1217746 ≠ iter k 10959713 ∧
    iter k 4874770 ≠ iter k 43872929 ∧
    iter k 9747730 ≠ iter k 87729569 ∧
    iter k 623832850 ≠ iter k 5614495649 ∧
    iter k 1246981906 ≠ iter k 11222837153 ∧
    iter k 2494459666 ≠ iter k 22450136993 ∧
    iter k 9976966930 ≠ iter k 89792702369 ∧
    iter k 79816847122 ≠ iter k 718351624097 ∧
    iter k 159730921234 ≠ iter k 1437578291105 ∧
    iter k 276027720101650 ≠ iter k 2484249480914849 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1057
