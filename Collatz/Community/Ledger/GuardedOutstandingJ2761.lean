set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2761.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2761, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2761 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2761.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2761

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










/-- Cell 0 at j = 2761: u = 0 + 2761*2 = 5522, B = 3180754, arrivals 71/98. -/
theorem cell0_arrivals :
    iter 71 3180754 = 1 ∧ iter 98 28626785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3180754 ↔ P 28626785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3180754 ≠ iter k 28626785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2761: u = 1 + 2761*4 = 11045, B = 6362002, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 6362002 = 1 ∧ iter 148 57258017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6362002 ↔ P 57258017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 18179. -/
theorem cell1_meet : iter 56 6362002 = iter 56 57258017 := by
  decide +kernel
/-- Cell 2 at j = 2761: u = 7 + 2761*8 = 22095, B = 12726802, arrivals 73/130. -/
theorem cell2_arrivals :
    iter 73 12726802 = 1 ∧ iter 130 114541217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12726802 ↔ P 114541217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12726802 ≠ iter k 114541217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2761: u = 11 + 2761*16 = 44187, B = 25451794, arrivals 104/74. -/
theorem cell3_arrivals :
    iter 104 25451794 = 1 ∧ iter 74 229066145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25451794 ↔ P 229066145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 25451794 = iter 103 229066145 := by
  decide +kernel
/-- Cell 4 at j = 2761: u = 19 + 2761*32 = 88371, B = 50901778, arrivals 151/159. -/
theorem cell4_arrivals :
    iter 151 50901778 = 1 ∧ iter 159 458116001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50901778 ↔ P 458116001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50901778 = iter 158 458116001 := by
  decide +kernel
/-- Cell 5 at j = 2761: u = 3 + 2761*64 = 176707, B = 101783314, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 101783314 = 1 ∧ iter 106 916049825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101783314 ↔ P 916049825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 25792994. -/
theorem cell5_meet : iter 21 101783314 = iter 21 916049825 := by
  decide +kernel
/-- Cell 6 at j = 2761: u = 99 + 2761*128 = 353507, B = 203620114, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 203620114 = 1 ∧ iter 107 1832581025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203620114 ↔ P 1832581025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 34399694. -/
theorem cell6_meet : iter 20 203620114 = iter 20 1832581025 := by
  decide +kernel
/-- Cell 7 at j = 2761: u = 35 + 2761*256 = 706851, B = 407146258, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 407146258 = 1 ∧ iter 108 3664316321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407146258 ↔ P 3664316321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 61140899. -/
theorem cell7_meet : iter 17 407146258 = iter 17 3664316321 := by
  decide +kernel
/-- Cell 8 at j = 2761: u = 419 + 2761*512 = 1414051, B = 814493458, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 814493458 = 1 ∧ iter 155 7330441121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814493458 ↔ P 7330441121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 45866990. -/
theorem cell8_meet : iter 20 814493458 = iter 20 7330441121 := by
  decide +kernel
/-- Cell 9 at j = 2761: u = 675 + 2761*1024 = 2827939, B = 1628892946, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1628892946 = 1 ∧ iter 137 14660036513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1628892946 ↔ P 14660036513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 45864344. -/
theorem cell9_meet : iter 21 1628892946 = iter 21 14660036513 := by
  decide +kernel
/-- Cell 10 at j = 2761: u = 163 + 2761*2048 = 5654691, B = 3257102098, arrivals 222/130. -/
theorem cell10_arrivals :
    iter 222 3257102098 = 1 ∧ iter 130 29313918881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3257102098 ↔ P 29313918881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3257102098 = iter 221 29313918881 := by
  decide +kernel
/-- Cell 11 at j = 2761: u = 1187 + 2761*4096 = 11310243, B = 6514700050, arrivals 158/131. -/
theorem cell11_arrivals :
    iter 158 6514700050 = 1 ∧ iter 131 58632300449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6514700050 ↔ P 58632300449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6514700050 ≠ iter k 58632300449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2761: u = 7331 + 2761*8192 = 22625443, B = 13032255250, arrivals 140/167. -/
theorem cell12_arrivals :
    iter 140 13032255250 = 1 ∧ iter 167 117290297249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13032255250 ↔ P 117290297249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13032255250 ≠ iter k 117290297249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2761: u = 3235 + 2761*16384 = 45239459, B = 26057928466, arrivals 225/225. -/
theorem cell13_arrivals :
    iter 225 26057928466 = 1 ∧ iter 225 234521356193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26057928466 ↔ P 234521356193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 380. -/
theorem cell13_meet : iter 156 26057928466 = iter 156 234521356193 := by
  decide +kernel
/-- Cell 14 at j = 2761: u = 11427 + 2761*32768 = 90483875, B = 52118712082, arrivals 253/161. -/
theorem cell14_arrivals :
    iter 253 52118712082 = 1 ∧ iter 161 469068408737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52118712082 ↔ P 469068408737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 252, value 2. -/
theorem cell14_meet : iter 252 52118712082 = iter 252 469068408737 := by
  decide +kernel
/-- Cell 16 at j = 2761: u = 27811 + 2761*131072 = 361917603, B = 208464539410, arrivals 255/228. -/
theorem cell16_arrivals :
    iter 255 208464539410 = 1 ∧ iter 228 1876180854689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208464539410 ↔ P 1876180854689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 208464539410 ≠ iter k 1876180854689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2761: u = 224419 + 2761*262144 = 724004003, B = 417026305810, arrivals 191/164. -/
theorem cell17_arrivals :
    iter 191 417026305810 = 1 ∧ iter 164 3753236752289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417026305810 ↔ P 3753236752289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 417026305810 ≠ iter k 3753236752289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2761: u = 93347 + 2761*524288 = 1447652515, B = 833847848722, arrivals 257/257. -/
theorem cell18_arrivals :
    iter 257 833847848722 = 1 ∧ iter 257 7504630638497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833847848722 ↔ P 7504630638497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 10109. -/
theorem cell18_meet : iter 142 833847848722 = iter 142 7504630638497 := by
  decide +kernel
/-- Cell 28 at j = 2761: u = 409824419 + 2761*452984832 = 1251100945571, B = 720634144648978, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 720634144648978 = 1 ∧ iter 216 6485707301840801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720634144648978 ↔ P 6485707301840801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 97, value 4478582. -/
theorem cell28_meet : iter 97 720634144648978 = iter 97 6485707301840801 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2761: [0, 2, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3180754 ≠ iter k 28626785 ∧
    iter k 12726802 ≠ iter k 114541217 ∧
    iter k 6514700050 ≠ iter k 58632300449 ∧
    iter k 13032255250 ≠ iter k 117290297249 ∧
    iter k 208464539410 ≠ iter k 1876180854689 ∧
    iter k 417026305810 ≠ iter k 3753236752289 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2761
