set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 872.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 872, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 872 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 872.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ872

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










/-- Cell 0 at j = 872: u = 0 + 872*2 = 1744, B = 1004626, arrivals 109/63. -/
theorem cell0_arrivals :
    iter 109 1004626 = 1 ∧ iter 63 9041633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004626 ↔ P 9041633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 1004626 = iter 108 9041633 := by
  decide +kernel
/-- Cell 1 at j = 872: u = 1 + 872*4 = 3489, B = 2009746, arrivals 121/91. -/
theorem cell1_arrivals :
    iter 121 2009746 = 1 ∧ iter 91 18087713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2009746 ↔ P 18087713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 2009746 = iter 120 18087713 := by
  decide +kernel
/-- Cell 2 at j = 872: u = 7 + 872*8 = 6983, B = 4022290, arrivals 65/95. -/
theorem cell2_arrivals :
    iter 65 4022290 = 1 ∧ iter 95 36200609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4022290 ↔ P 36200609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 4022290 = iter 94 36200609 := by
  decide +kernel
/-- Cell 3 at j = 872: u = 11 + 872*16 = 13963, B = 8042770, arrivals 169/169. -/
theorem cell3_arrivals :
    iter 169 8042770 = 1 ∧ iter 169 72384929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8042770 ↔ P 72384929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 13619. -/
theorem cell3_meet : iter 52 8042770 = iter 52 72384929 := by
  decide +kernel
/-- Cell 4 at j = 872: u = 19 + 872*32 = 27923, B = 16083730, arrivals 124/151. -/
theorem cell4_arrivals :
    iter 124 16083730 = 1 ∧ iter 151 144753569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16083730 ↔ P 144753569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16083730 ≠ iter k 144753569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 872: u = 3 + 872*64 = 55811, B = 32147218, arrivals 171/114. -/
theorem cell5_arrivals :
    iter 171 32147218 = 1 ∧ iter 114 289324961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32147218 ↔ P 289324961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32147218 ≠ iter k 289324961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 872: u = 99 + 872*128 = 111715, B = 64347922, arrivals 118/237. -/
theorem cell6_arrivals :
    iter 118 64347922 = 1 ∧ iter 237 579131297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64347922 ↔ P 579131297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 64347922 ≠ iter k 579131297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 872: u = 35 + 872*256 = 223267, B = 128601874, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 128601874 = 1 ∧ iter 100 1157416865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128601874 ↔ P 1157416865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12874709. -/
theorem cell7_meet : iter 16 128601874 = iter 16 1157416865 := by
  decide +kernel
/-- Cell 8 at j = 872: u = 419 + 872*512 = 446883, B = 257404690, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 257404690 = 1 ∧ iter 117 2316642209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257404690 ↔ P 2316642209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 19327151. -/
theorem cell8_meet : iter 18 257404690 = iter 18 2316642209 := by
  decide +kernel
/-- Cell 9 at j = 872: u = 675 + 872*1024 = 893603, B = 514715410, arrivals 156/102. -/
theorem cell9_arrivals :
    iter 156 514715410 = 1 ∧ iter 102 4632438689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514715410 ↔ P 4632438689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 514715410 = iter 155 4632438689 := by
  decide +kernel
/-- Cell 10 at j = 872: u = 163 + 872*2048 = 1786019, B = 1028747026, arrivals 149/149. -/
theorem cell10_arrivals :
    iter 149 1028747026 = 1 ∧ iter 149 9258723233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028747026 ↔ P 9258723233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 98093. -/
theorem cell10_meet : iter 72 1028747026 = iter 72 9258723233 := by
  decide +kernel
/-- Cell 11 at j = 872: u = 1187 + 872*4096 = 3572899, B = 2057989906, arrivals 131/120. -/
theorem cell11_arrivals :
    iter 131 2057989906 = 1 ∧ iter 120 18521909153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2057989906 ↔ P 18521909153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2057989906 ≠ iter k 18521909153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 872: u = 7331 + 872*8192 = 7150755, B = 4118834962, arrivals 113/327. -/
theorem cell12_arrivals :
    iter 113 4118834962 = 1 ∧ iter 327 37069514657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4118834962 ↔ P 37069514657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 326, value 2. -/
theorem cell12_meet : iter 326 4118834962 = iter 326 37069514657 := by
  decide +kernel
/-- Cell 13 at j = 872: u = 3235 + 872*16384 = 14290083, B = 8231087890, arrivals 171/217. -/
theorem cell13_arrivals :
    iter 171 8231087890 = 1 ∧ iter 217 74079791009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8231087890 ↔ P 74079791009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 8231087890 = iter 216 74079791009 := by
  decide +kernel
/-- Cell 14 at j = 872: u = 11427 + 872*32768 = 28585123, B = 16465030930, arrivals 107/218. -/
theorem cell14_arrivals :
    iter 107 16465030930 = 1 ∧ iter 218 148185278369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16465030930 ↔ P 148185278369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16465030930 ≠ iter k 148185278369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 872: u = 27811 + 872*131072 = 114322595, B = 65849814802, arrivals 163/109. -/
theorem cell16_arrivals :
    iter 163 65849814802 = 1 ∧ iter 109 592648333217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65849814802 ↔ P 592648333217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 65849814802 = iter 162 592648333217 := by
  decide +kernel
/-- Cell 17 at j = 872: u = 224419 + 872*262144 = 228813987, B = 131796856594, arrivals 164/183. -/
theorem cell17_arrivals :
    iter 164 131796856594 = 1 ∧ iter 183 1186171709345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131796856594 ↔ P 1186171709345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 131796856594 ≠ iter k 1186171709345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 872: u = 93347 + 872*524288 = 457272483, B = 263388950290, arrivals 176/176. -/
theorem cell18_arrivals :
    iter 176 263388950290 = 1 ∧ iter 176 2370500552609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263388950290 ↔ P 2370500552609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 5155940. -/
theorem cell18_meet : iter 41 263388950290 = iter 41 2370500552609 := by
  decide +kernel
/-- Cell 28 at j = 872: u = 409824419 + 872*452984832 = 395412597923, B = 227757656403730, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 227757656403730 = 1 ∧ iter 197 2049818907633569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227757656403730 ↔ P 2049818907633569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 160503955373. -/
theorem cell28_meet : iter 39 227757656403730 = iter 39 2049818907633569 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 872: [4, 5, 6, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16083730 ≠ iter k 144753569 ∧
    iter k 32147218 ≠ iter k 289324961 ∧
    iter k 64347922 ≠ iter k 579131297 ∧
    iter k 2057989906 ≠ iter k 18521909153 ∧
    iter k 16465030930 ≠ iter k 148185278369 ∧
    iter k 131796856594 ≠ iter k 1186171709345 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ872
