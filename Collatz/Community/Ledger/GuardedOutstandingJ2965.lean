set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2965.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2965, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2965 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2965.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2965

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










/-- Cell 0 at j = 2965: u = 0 + 2965*2 = 5930, B = 3415762, arrivals 60/128. -/
theorem cell0_arrivals :
    iter 60 3415762 = 1 ∧ iter 128 30741857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3415762 ↔ P 30741857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3415762 = iter 127 30741857 := by
  decide +kernel
/-- Cell 1 at j = 2965: u = 1 + 2965*4 = 11861, B = 6832018, arrivals 56/91. -/
theorem cell1_arrivals :
    iter 56 6832018 = 1 ∧ iter 91 61488161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6832018 ↔ P 61488161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6832018 ≠ iter k 61488161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2965: u = 7 + 2965*8 = 23727, B = 13666834, arrivals 141/130. -/
theorem cell2_arrivals :
    iter 141 13666834 = 1 ∧ iter 130 123001505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13666834 ↔ P 123001505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13666834 ≠ iter k 123001505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2965: u = 11 + 2965*16 = 47451, B = 27331858, arrivals 90/142. -/
theorem cell3_arrivals :
    iter 90 27331858 = 1 ∧ iter 142 245986721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27331858 ↔ P 245986721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 27331858 = iter 141 245986721 := by
  decide +kernel
/-- Cell 4 at j = 2965: u = 19 + 2965*32 = 94899, B = 54661906, arrivals 159/75. -/
theorem cell4_arrivals :
    iter 159 54661906 = 1 ∧ iter 75 491957153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54661906 ↔ P 491957153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 54661906 = iter 158 491957153 := by
  decide +kernel
/-- Cell 5 at j = 2965: u = 3 + 2965*64 = 189763, B = 109303570, arrivals 168/76. -/
theorem cell5_arrivals :
    iter 168 109303570 = 1 ∧ iter 76 983732129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109303570 ↔ P 983732129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 109303570 = iter 167 983732129 := by
  decide +kernel
/-- Cell 6 at j = 2965: u = 99 + 2965*128 = 379619, B = 218660626, arrivals 112/145. -/
theorem cell6_arrivals :
    iter 112 218660626 = 1 ∧ iter 145 1967945633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218660626 ↔ P 1967945633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 218660626 ≠ iter k 1967945633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2965: u = 35 + 2965*256 = 759075, B = 437227282, arrivals 132/162. -/
theorem cell7_arrivals :
    iter 132 437227282 = 1 ∧ iter 162 3935045537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437227282 ↔ P 3935045537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 437227282 = iter 161 3935045537 := by
  decide +kernel
/-- Cell 8 at j = 2965: u = 419 + 2965*512 = 1518499, B = 874655506, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 874655506 = 1 ∧ iter 106 7871899553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874655506 ↔ P 7871899553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 36941195. -/
theorem cell8_meet : iter 22 874655506 = iter 22 7871899553 := by
  decide +kernel
/-- Cell 9 at j = 2965: u = 675 + 2965*1024 = 3036835, B = 1749217042, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1749217042 = 1 ∧ iter 145 15742953377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1749217042 ↔ P 15742953377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 5194577. -/
theorem cell9_meet : iter 29 1749217042 = iter 29 15742953377 := by
  decide +kernel
/-- Cell 10 at j = 2965: u = 163 + 2965*2048 = 6072483, B = 3497750290, arrivals 165/303. -/
theorem cell10_arrivals :
    iter 165 3497750290 = 1 ∧ iter 303 31479752609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3497750290 ↔ P 31479752609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 302, value 2. -/
theorem cell10_meet : iter 302 3497750290 = iter 302 31479752609 := by
  decide +kernel
/-- Cell 11 at j = 2965: u = 1187 + 2965*4096 = 12145827, B = 6995996434, arrivals 166/182. -/
theorem cell11_arrivals :
    iter 166 6995996434 = 1 ∧ iter 182 62963967905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6995996434 ↔ P 62963967905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 6995996434 = iter 181 62963967905 := by
  decide +kernel
/-- Cell 12 at j = 2965: u = 7331 + 2965*8192 = 24296611, B = 13994848018, arrivals 102/240. -/
theorem cell12_arrivals :
    iter 102 13994848018 = 1 ∧ iter 240 125953632161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13994848018 ↔ P 125953632161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 13994848018 = iter 239 125953632161 := by
  decide +kernel
/-- Cell 13 at j = 2965: u = 3235 + 2965*16384 = 48581795, B = 27983114002, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 27983114002 = 1 ∧ iter 168 251848026017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27983114002 ↔ P 251848026017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 4930022. -/
theorem cell13_meet : iter 41 27983114002 = iter 41 251848026017 := by
  decide +kernel
/-- Cell 14 at j = 2965: u = 11427 + 2965*32768 = 97168547, B = 55969083154, arrivals 280/223. -/
theorem cell14_arrivals :
    iter 280 55969083154 = 1 ∧ iter 223 503721748385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55969083154 ↔ P 503721748385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55969083154 ≠ iter k 503721748385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2965: u = 27811 + 2965*131072 = 388656291, B = 223866023698, arrivals 141/152. -/
theorem cell16_arrivals :
    iter 141 223866023698 = 1 ∧ iter 152 2014794213281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223866023698 ↔ P 2014794213281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 223866023698 ≠ iter k 2014794213281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2965: u = 224419 + 2965*262144 = 777481379, B = 447829274386, arrivals 210/161. -/
theorem cell17_arrivals :
    iter 210 447829274386 = 1 ∧ iter 161 4030463469473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447829274386 ↔ P 4030463469473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 447829274386 ≠ iter k 4030463469473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2965: u = 93347 + 2965*524288 = 1554607267, B = 895453785874, arrivals 173/273. -/
theorem cell18_arrivals :
    iter 173 895453785874 = 1 ∧ iter 273 8059084072865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895453785874 ↔ P 8059084072865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 895453785874 = iter 272 8059084072865 := by
  decide +kernel
/-- Cell 28 at j = 2965: u = 409824419 + 2965*452984832 = 1343509851299, B = 773861674348306, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 773861674348306 = 1 ∧ iter 251 6964755069134753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773861674348306 ↔ P 6964755069134753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 159, value 5798. -/
theorem cell28_meet : iter 159 773861674348306 = iter 159 6964755069134753 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2965: [1, 2, 6, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6832018 ≠ iter k 61488161 ∧
    iter k 13666834 ≠ iter k 123001505 ∧
    iter k 218660626 ≠ iter k 1967945633 ∧
    iter k 55969083154 ≠ iter k 503721748385 ∧
    iter k 223866023698 ≠ iter k 2014794213281 ∧
    iter k 447829274386 ≠ iter k 4030463469473 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2965
