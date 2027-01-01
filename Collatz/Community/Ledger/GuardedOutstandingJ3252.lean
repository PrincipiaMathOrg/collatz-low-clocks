set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3252.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3252, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3252 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3252.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3252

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










/-- Cell 0 at j = 3252: u = 0 + 3252*2 = 6504, B = 3746386, arrivals 76/95. -/
theorem cell0_arrivals :
    iter 76 3746386 = 1 ∧ iter 95 33717473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3746386 ↔ P 33717473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3746386 ≠ iter k 33717473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3252: u = 1 + 3252*4 = 13009, B = 7493266, arrivals 107/77. -/
theorem cell1_arrivals :
    iter 107 7493266 = 1 ∧ iter 77 67439393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7493266 ↔ P 67439393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 7493266 = iter 106 67439393 := by
  decide +kernel
/-- Cell 2 at j = 3252: u = 7 + 3252*8 = 26023, B = 14989330, arrivals 108/116. -/
theorem cell2_arrivals :
    iter 108 14989330 = 1 ∧ iter 116 134903969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14989330 ↔ P 134903969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14989330 = iter 115 134903969 := by
  decide +kernel
/-- Cell 3 at j = 3252: u = 11 + 3252*16 = 52043, B = 29976850, arrivals 220/239. -/
theorem cell3_arrivals :
    iter 220 29976850 = 1 ∧ iter 239 269791649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29976850 ↔ P 269791649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29976850 ≠ iter k 269791649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3252: u = 19 + 3252*32 = 104083, B = 59951890, arrivals 221/156. -/
theorem cell4_arrivals :
    iter 221 59951890 = 1 ∧ iter 156 539567009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59951890 ↔ P 539567009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59951890 ≠ iter k 539567009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3252: u = 3 + 3252*64 = 208131, B = 119883538, arrivals 111/100. -/
theorem cell5_arrivals :
    iter 111 119883538 = 1 ∧ iter 100 1078951841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119883538 ↔ P 1078951841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119883538 ≠ iter k 1078951841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3252: u = 99 + 3252*128 = 416355, B = 239820562, arrivals 112/131. -/
theorem cell6_arrivals :
    iter 112 239820562 = 1 ∧ iter 131 2158385057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239820562 ↔ P 2158385057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 239820562 ≠ iter k 2158385057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3252: u = 35 + 3252*256 = 832547, B = 479547154, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 479547154 = 1 ∧ iter 83 4315924385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479547154 ↔ P 4315924385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48008864. -/
theorem cell7_meet : iter 16 479547154 = iter 16 4315924385 := by
  decide +kernel
/-- Cell 8 at j = 3252: u = 419 + 3252*512 = 1665443, B = 959295250, arrivals 149/114. -/
theorem cell8_arrivals :
    iter 149 959295250 = 1 ∧ iter 114 8633657249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959295250 ↔ P 8633657249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 959295250 ≠ iter k 8633657249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3252: u = 675 + 3252*1024 = 3330723, B = 1918496530, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1918496530 = 1 ∧ iter 161 17266468769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1918496530 ↔ P 17266468769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 65117. -/
theorem cell9_meet : iter 83 1918496530 = iter 83 17266468769 := by
  decide +kernel
/-- Cell 10 at j = 3252: u = 163 + 3252*2048 = 6660259, B = 3836309266, arrivals 116/189. -/
theorem cell10_arrivals :
    iter 116 3836309266 = 1 ∧ iter 189 34526783393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3836309266 ↔ P 34526783393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3836309266 ≠ iter k 34526783393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3252: u = 1187 + 3252*4096 = 13321379, B = 7673114386, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 7673114386 = 1 ∧ iter 101 69058029473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7673114386 ↔ P 69058029473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 81018758. -/
theorem cell11_meet : iter 24 7673114386 = iter 24 69058029473 := by
  decide +kernel
/-- Cell 12 at j = 3252: u = 7331 + 3252*8192 = 26647715, B = 15349083922, arrivals 118/164. -/
theorem cell12_arrivals :
    iter 118 15349083922 = 1 ∧ iter 164 138141755297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15349083922 ↔ P 138141755297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 15349083922 = iter 163 138141755297 := by
  decide +kernel
/-- Cell 13 at j = 3252: u = 3235 + 3252*16384 = 53284003, B = 30691585810, arrivals 108/154. -/
theorem cell13_arrivals :
    iter 108 30691585810 = 1 ∧ iter 154 276224272289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30691585810 ↔ P 276224272289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30691585810 = iter 153 276224272289 := by
  decide +kernel
/-- Cell 14 at j = 3252: u = 11427 + 3252*32768 = 106572963, B = 61386026770, arrivals 139/166. -/
theorem cell14_arrivals :
    iter 139 61386026770 = 1 ∧ iter 166 552474240929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61386026770 ↔ P 552474240929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61386026770 ≠ iter k 552474240929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3252: u = 27811 + 3252*131072 = 426273955, B = 245533798162, arrivals 195/157. -/
theorem cell16_arrivals :
    iter 195 245533798162 = 1 ∧ iter 157 2209804183457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245533798162 ↔ P 2209804183457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 245533798162 = iter 194 2209804183457 := by
  decide +kernel
/-- Cell 17 at j = 3252: u = 224419 + 3252*262144 = 852716707, B = 491164823314, arrivals 93/158. -/
theorem cell17_arrivals :
    iter 93 491164823314 = 1 ∧ iter 158 4420483409825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491164823314 ↔ P 4420483409825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 491164823314 ≠ iter k 4420483409825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3252: u = 93347 + 3252*524288 = 1705077923, B = 982124883730, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 982124883730 = 1 ∧ iter 197 8839123953569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982124883730 ↔ P 8839123953569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 7698872. -/
theorem cell18_meet : iter 55 982124883730 = iter 55 8839123953569 := by
  decide +kernel
/-- Cell 28 at j = 3252: u = 409824419 + 3252*452984832 = 1473516498083, B = 848745502895890, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 848745502895890 = 1 ∧ iter 297 7638709526063009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848745502895890 ↔ P 7638709526063009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 2474921. -/
theorem cell28_meet : iter 171 848745502895890 = iter 171 7638709526063009 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3252: [0, 3, 4, 5, 6, 8, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3746386 ≠ iter k 33717473 ∧
    iter k 29976850 ≠ iter k 269791649 ∧
    iter k 59951890 ≠ iter k 539567009 ∧
    iter k 119883538 ≠ iter k 1078951841 ∧
    iter k 239820562 ≠ iter k 2158385057 ∧
    iter k 959295250 ≠ iter k 8633657249 ∧
    iter k 3836309266 ≠ iter k 34526783393 ∧
    iter k 61386026770 ≠ iter k 552474240929 ∧
    iter k 491164823314 ≠ iter k 4420483409825 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3252
