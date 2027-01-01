set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3762.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3762, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3762 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3762.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3762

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










/-- Cell 0 at j = 3762: u = 0 + 3762*2 = 7524, B = 4333906, arrivals 176/260. -/
theorem cell0_arrivals :
    iter 176 4333906 = 1 ∧ iter 260 39005153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4333906 ↔ P 39005153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 259, value 2. -/
theorem cell0_meet : iter 259 4333906 = iter 259 39005153 := by
  decide +kernel
/-- Cell 1 at j = 3762: u = 1 + 3762*4 = 15049, B = 8668306, arrivals 82/120. -/
theorem cell1_arrivals :
    iter 82 8668306 = 1 ∧ iter 120 78014753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8668306 ↔ P 78014753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8668306 = iter 119 78014753 := by
  decide +kernel
/-- Cell 2 at j = 3762: u = 7 + 3762*8 = 30103, B = 17339410, arrivals 67/121. -/
theorem cell2_arrivals :
    iter 67 17339410 = 1 ∧ iter 121 156054689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17339410 ↔ P 156054689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 17339410 = iter 120 156054689 := by
  decide +kernel
/-- Cell 3 at j = 3762: u = 11 + 3762*16 = 60203, B = 34677010, arrivals 179/141. -/
theorem cell3_arrivals :
    iter 179 34677010 = 1 ∧ iter 141 312093089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34677010 ↔ P 312093089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 34677010 = iter 178 312093089 := by
  decide +kernel
/-- Cell 4 at j = 3762: u = 19 + 3762*32 = 120403, B = 69352210, arrivals 142/69. -/
theorem cell4_arrivals :
    iter 142 69352210 = 1 ∧ iter 69 624169889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69352210 ↔ P 624169889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69352210 ≠ iter k 624169889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3762: u = 3 + 3762*64 = 240771, B = 138684178, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 138684178 = 1 ∧ iter 105 1248157601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138684178 ↔ P 1248157601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 4169927. -/
theorem cell5_meet : iter 32 138684178 = iter 32 1248157601 := by
  decide +kernel
/-- Cell 6 at j = 3762: u = 99 + 3762*128 = 481635, B = 277421842, arrivals 125/106. -/
theorem cell6_arrivals :
    iter 125 277421842 = 1 ∧ iter 106 2496796577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277421842 ↔ P 2496796577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 277421842 ≠ iter k 2496796577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3762: u = 35 + 3762*256 = 963107, B = 554749714, arrivals 88/145. -/
theorem cell7_arrivals :
    iter 88 554749714 = 1 ∧ iter 145 4992747425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554749714 ↔ P 4992747425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 554749714 ≠ iter k 4992747425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3762: u = 419 + 3762*512 = 1926563, B = 1109700370, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1109700370 = 1 ∧ iter 127 9987303329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109700370 ↔ P 9987303329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 187473386. -/
theorem cell8_meet : iter 20 1109700370 = iter 20 9987303329 := by
  decide +kernel
/-- Cell 9 at j = 3762: u = 675 + 3762*1024 = 3852963, B = 2219306770, arrivals 139/128. -/
theorem cell9_arrivals :
    iter 139 2219306770 = 1 ∧ iter 128 19973760929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2219306770 ↔ P 19973760929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2219306770 ≠ iter k 19973760929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3762: u = 163 + 3762*2048 = 7704739, B = 4437929746, arrivals 186/270. -/
theorem cell10_arrivals :
    iter 186 4437929746 = 1 ∧ iter 270 39941367713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4437929746 ↔ P 39941367713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 269, value 2. -/
theorem cell10_meet : iter 269 4437929746 = iter 269 39941367713 := by
  decide +kernel
/-- Cell 11 at j = 3762: u = 1187 + 3762*4096 = 15410339, B = 8876355346, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 8876355346 = 1 ∧ iter 114 79887198113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8876355346 ↔ P 79887198113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 1056773. -/
theorem cell11_meet : iter 59 8876355346 = iter 59 79887198113 := by
  decide +kernel
/-- Cell 12 at j = 3762: u = 7331 + 3762*8192 = 30825635, B = 17755565842, arrivals 77/158. -/
theorem cell12_arrivals :
    iter 77 17755565842 = 1 ∧ iter 158 159800092577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17755565842 ↔ P 159800092577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17755565842 ≠ iter k 159800092577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3762: u = 3235 + 3762*16384 = 61639843, B = 35504549650, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 35504549650 = 1 ∧ iter 189 319540946849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35504549650 ↔ P 319540946849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 28148114. -/
theorem cell13_meet : iter 42 35504549650 = iter 42 319540946849 := by
  decide +kernel
/-- Cell 14 at j = 3762: u = 11427 + 3762*32768 = 123284643, B = 71011954450, arrivals 133/217. -/
theorem cell14_arrivals :
    iter 133 71011954450 = 1 ∧ iter 217 639107590049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71011954450 ↔ P 639107590049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 71011954450 = iter 216 639107590049 := by
  decide +kernel
/-- Cell 16 at j = 3762: u = 27811 + 3762*131072 = 493120675, B = 284037508882, arrivals 119/276. -/
theorem cell16_arrivals :
    iter 119 284037508882 = 1 ∧ iter 276 2556337579937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284037508882 ↔ P 2556337579937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 284037508882 ≠ iter k 2556337579937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3762: u = 224419 + 3762*262144 = 986410147, B = 568172244754, arrivals 82/166. -/
theorem cell17_arrivals :
    iter 82 568172244754 = 1 ∧ iter 166 5113550202785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568172244754 ↔ P 5113550202785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 568172244754 = iter 165 5113550202785 := by
  decide +kernel
/-- Cell 18 at j = 3762: u = 93347 + 3762*524288 = 1972464803, B = 1136139726610, arrivals 221/183. -/
theorem cell18_arrivals :
    iter 221 1136139726610 = 1 ∧ iter 183 10225257539489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136139726610 ↔ P 10225257539489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1136139726610 = iter 220 10225257539489 := by
  decide +kernel
/-- Cell 28 at j = 3762: u = 409824419 + 3762*452984832 = 1704538762403, B = 981814327144210, arrivals 386/283. -/
theorem cell28_arrivals :
    iter 386 981814327144210 = 1 ∧ iter 283 8836328944297889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981814327144210 ↔ P 8836328944297889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 981814327144210 ≠ iter k 8836328944297889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3762: [4, 6, 7, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 69352210 ≠ iter k 624169889 ∧
    iter k 277421842 ≠ iter k 2496796577 ∧
    iter k 554749714 ≠ iter k 4992747425 ∧
    iter k 2219306770 ≠ iter k 19973760929 ∧
    iter k 17755565842 ≠ iter k 159800092577 ∧
    iter k 284037508882 ≠ iter k 2556337579937 ∧
    iter k 981814327144210 ≠ iter k 8836328944297889 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3762
