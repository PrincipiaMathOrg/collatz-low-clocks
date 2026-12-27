set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2835.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2835, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2835 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2835.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2835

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










/-- Cell 0 at j = 2835: u = 0 + 2835*2 = 5670, B = 3266002, arrivals 155/155. -/
theorem cell0_arrivals :
    iter 155 3266002 = 1 ∧ iter 155 29394017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3266002 ↔ P 29394017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 589214. -/
theorem cell0_meet : iter 31 3266002 = iter 31 29394017 := by
  decide +kernel
/-- Cell 1 at j = 2835: u = 1 + 2835*4 = 11341, B = 6532498, arrivals 137/194. -/
theorem cell1_arrivals :
    iter 137 6532498 = 1 ∧ iter 194 58792481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6532498 ↔ P 58792481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6532498 ≠ iter k 58792481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2835: u = 7 + 2835*8 = 22687, B = 13067794, arrivals 81/184. -/
theorem cell2_arrivals :
    iter 81 13067794 = 1 ∧ iter 184 117610145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13067794 ↔ P 117610145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13067794 ≠ iter k 117610145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2835: u = 11 + 2835*16 = 45371, B = 26133778, arrivals 261/120. -/
theorem cell3_arrivals :
    iter 261 26133778 = 1 ∧ iter 120 235204001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26133778 ↔ P 235204001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26133778 ≠ iter k 235204001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2835: u = 19 + 2835*32 = 90739, B = 52265746, arrivals 270/86. -/
theorem cell4_arrivals :
    iter 270 52265746 = 1 ∧ iter 86 470391713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52265746 ↔ P 470391713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 269, value 2. -/
theorem cell4_meet : iter 269 52265746 = iter 269 470391713 := by
  decide +kernel
/-- Cell 5 at j = 2835: u = 3 + 2835*64 = 181443, B = 104511250, arrivals 87/160. -/
theorem cell5_arrivals :
    iter 87 104511250 = 1 ∧ iter 160 940601249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104511250 ↔ P 940601249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 104511250 ≠ iter k 940601249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2835: u = 99 + 2835*128 = 362979, B = 209075986, arrivals 88/88. -/
theorem cell6_arrivals :
    iter 88 209075986 = 1 ∧ iter 88 1881683873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209075986 ↔ P 1881683873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 42005. -/
theorem cell6_meet : iter 63 209075986 = iter 63 1881683873 := by
  decide +kernel
/-- Cell 7 at j = 2835: u = 35 + 2835*256 = 725795, B = 418058002, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 418058002 = 1 ∧ iter 124 3762522017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418058002 ↔ P 3762522017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 141253895. -/
theorem cell7_meet : iter 19 418058002 = iter 19 3762522017 := by
  decide +kernel
/-- Cell 8 at j = 2835: u = 419 + 2835*512 = 1451939, B = 836316946, arrivals 125/90. -/
theorem cell8_arrivals :
    iter 125 836316946 = 1 ∧ iter 90 7526852513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836316946 ↔ P 7526852513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 836316946 ≠ iter k 7526852513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2835: u = 675 + 2835*1024 = 2903715, B = 1672539922, arrivals 91/153. -/
theorem cell9_arrivals :
    iter 91 1672539922 = 1 ∧ iter 153 15052859297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1672539922 ↔ P 15052859297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1672539922 = iter 152 15052859297 := by
  decide +kernel
/-- Cell 10 at j = 2835: u = 163 + 2835*2048 = 5806243, B = 3344396050, arrivals 127/154. -/
theorem cell10_arrivals :
    iter 127 3344396050 = 1 ∧ iter 154 30099564449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3344396050 ↔ P 30099564449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3344396050 ≠ iter k 30099564449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2835: u = 1187 + 2835*4096 = 11613347, B = 6689287954, arrivals 147/334. -/
theorem cell11_arrivals :
    iter 147 6689287954 = 1 ∧ iter 334 60203591585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6689287954 ↔ P 60203591585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6689287954 ≠ iter k 60203591585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2835: u = 7331 + 2835*8192 = 23231651, B = 13381431058, arrivals 129/232. -/
theorem cell12_arrivals :
    iter 129 13381431058 = 1 ∧ iter 232 120432879521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13381431058 ↔ P 120432879521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13381431058 ≠ iter k 120432879521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2835: u = 3235 + 2835*16384 = 46451875, B = 26756280082, arrivals 168/195. -/
theorem cell13_arrivals :
    iter 168 26756280082 = 1 ∧ iter 195 240806520737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26756280082 ↔ P 240806520737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26756280082 ≠ iter k 240806520737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2835: u = 11427 + 2835*32768 = 92908707, B = 53515415314, arrivals 158/150. -/
theorem cell14_arrivals :
    iter 158 53515415314 = 1 ∧ iter 150 481638737825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53515415314 ↔ P 481638737825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 53515415314 = iter 157 481638737825 := by
  decide +kernel
/-- Cell 16 at j = 2835: u = 27811 + 2835*131072 = 371616931, B = 214051352338, arrivals 301/133. -/
theorem cell16_arrivals :
    iter 301 214051352338 = 1 ∧ iter 133 1926462171041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214051352338 ↔ P 1926462171041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 300, value 2. -/
theorem cell16_meet : iter 300 214051352338 = iter 300 1926462171041 := by
  decide +kernel
/-- Cell 17 at j = 2835: u = 224419 + 2835*262144 = 743402659, B = 428199931666, arrivals 134/218. -/
theorem cell17_arrivals :
    iter 134 428199931666 = 1 ∧ iter 218 3853799384993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428199931666 ↔ P 3853799384993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 428199931666 = iter 217 3853799384993 := by
  decide +kernel
/-- Cell 18 at j = 2835: u = 93347 + 2835*524288 = 1486449827, B = 856195100434, arrivals 173/200. -/
theorem cell18_arrivals :
    iter 173 856195100434 = 1 ∧ iter 200 7705755903905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856195100434 ↔ P 7705755903905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 856195100434 ≠ iter k 7705755903905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2835: u = 409824419 + 2835*452984832 = 1284621823139, B = 739942170128146, arrivals 289/205. -/
theorem cell28_arrivals :
    iter 289 739942170128146 = 1 ∧ iter 205 6659479531153313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739942170128146 ↔ P 6659479531153313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 288, value 2. -/
theorem cell28_meet : iter 288 739942170128146 = iter 288 6659479531153313 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2835: [1, 2, 3, 5, 8, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6532498 ≠ iter k 58792481 ∧
    iter k 13067794 ≠ iter k 117610145 ∧
    iter k 26133778 ≠ iter k 235204001 ∧
    iter k 104511250 ≠ iter k 940601249 ∧
    iter k 836316946 ≠ iter k 7526852513 ∧
    iter k 3344396050 ≠ iter k 30099564449 ∧
    iter k 6689287954 ≠ iter k 60203591585 ∧
    iter k 13381431058 ≠ iter k 120432879521 ∧
    iter k 26756280082 ≠ iter k 240806520737 ∧
    iter k 856195100434 ≠ iter k 7705755903905 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2835
