set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2481.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2481, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2481 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2481.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2481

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










/-- Cell 0 at j = 2481: u = 0 + 2481*2 = 4962, B = 2858194, arrivals 150/101. -/
theorem cell0_arrivals :
    iter 150 2858194 = 1 ∧ iter 101 25723745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2858194 ↔ P 25723745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2858194 ≠ iter k 25723745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2481: u = 1 + 2481*4 = 9925, B = 5716882, arrivals 75/121. -/
theorem cell1_arrivals :
    iter 75 5716882 = 1 ∧ iter 121 51451937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5716882 ↔ P 51451937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5716882 = iter 120 51451937 := by
  decide +kernel
/-- Cell 2 at j = 2481: u = 7 + 2481*8 = 19855, B = 11436562, arrivals 76/160. -/
theorem cell2_arrivals :
    iter 76 11436562 = 1 ∧ iter 160 102929057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11436562 ↔ P 102929057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11436562 = iter 159 102929057 := by
  decide +kernel
/-- Cell 3 at j = 2481: u = 11 + 2481*16 = 39707, B = 22871314, arrivals 58/104. -/
theorem cell3_arrivals :
    iter 58 22871314 = 1 ∧ iter 104 205841825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22871314 ↔ P 205841825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 22871314 = iter 103 205841825 := by
  decide +kernel
/-- Cell 4 at j = 2481: u = 19 + 2481*32 = 79411, B = 45740818, arrivals 105/181. -/
theorem cell4_arrivals :
    iter 105 45740818 = 1 ∧ iter 181 411667361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45740818 ↔ P 411667361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 45740818 = iter 180 411667361 := by
  decide +kernel
/-- Cell 5 at j = 2481: u = 3 + 2481*64 = 158787, B = 91461394, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 91461394 = 1 ∧ iter 106 823152545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91461394 ↔ P 823152545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 11588654. -/
theorem cell5_meet : iter 22 91461394 = iter 22 823152545 := by
  decide +kernel
/-- Cell 6 at j = 2481: u = 99 + 2481*128 = 317667, B = 182976274, arrivals 91/229. -/
theorem cell6_arrivals :
    iter 91 182976274 = 1 ∧ iter 229 1646786465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182976274 ↔ P 1646786465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 228, value 2. -/
theorem cell6_meet : iter 228 182976274 = iter 228 1646786465 := by
  decide +kernel
/-- Cell 7 at j = 2481: u = 35 + 2481*256 = 635171, B = 365858578, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 365858578 = 1 ∧ iter 146 3292727201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365858578 ↔ P 3292727201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 54940754. -/
theorem cell7_meet : iter 17 365858578 = iter 17 3292727201 := by
  decide +kernel
/-- Cell 8 at j = 2481: u = 419 + 2481*512 = 1270691, B = 731918098, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 731918098 = 1 ∧ iter 109 6587262881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731918098 ↔ P 6587262881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 61825322. -/
theorem cell8_meet : iter 21 731918098 = iter 21 6587262881 := by
  decide +kernel
/-- Cell 9 at j = 2481: u = 675 + 2481*1024 = 2541219, B = 1463742226, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1463742226 = 1 ∧ iter 186 13173680033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1463742226 ↔ P 13173680033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 61821353. -/
theorem cell9_meet : iter 22 1463742226 = iter 22 13173680033 := by
  decide +kernel
/-- Cell 10 at j = 2481: u = 163 + 2481*2048 = 5081251, B = 2926800658, arrivals 111/149. -/
theorem cell10_arrivals :
    iter 111 2926800658 = 1 ∧ iter 149 26341205921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2926800658 ↔ P 26341205921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2926800658 = iter 148 26341205921 := by
  decide +kernel
/-- Cell 11 at j = 2481: u = 1187 + 2481*4096 = 10163363, B = 5854097170, arrivals 161/177. -/
theorem cell11_arrivals :
    iter 161 5854097170 = 1 ∧ iter 177 52686874529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5854097170 ↔ P 52686874529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 5854097170 = iter 176 52686874529 := by
  decide +kernel
/-- Cell 12 at j = 2481: u = 7331 + 2481*8192 = 20331683, B = 11711049490, arrivals 170/178. -/
theorem cell12_arrivals :
    iter 170 11711049490 = 1 ∧ iter 178 105399445409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11711049490 ↔ P 105399445409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 11711049490 = iter 177 105399445409 := by
  decide +kernel
/-- Cell 13 at j = 2481: u = 3235 + 2481*16384 = 40651939, B = 23415516946, arrivals 114/152. -/
theorem cell13_arrivals :
    iter 114 23415516946 = 1 ∧ iter 152 210739652513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23415516946 ↔ P 210739652513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 23415516946 = iter 151 210739652513 := by
  decide +kernel
/-- Cell 14 at j = 2481: u = 11427 + 2481*32768 = 81308835, B = 46833889042, arrivals 180/164. -/
theorem cell14_arrivals :
    iter 180 46833889042 = 1 ∧ iter 164 421505001377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46833889042 ↔ P 421505001377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 46833889042 = iter 179 421505001377 := by
  decide +kernel
/-- Cell 16 at j = 2481: u = 27811 + 2481*131072 = 325217443, B = 187325247250, arrivals 166/155. -/
theorem cell16_arrivals :
    iter 166 187325247250 = 1 ∧ iter 155 1685927225249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187325247250 ↔ P 1685927225249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 187325247250 ≠ iter k 1685927225249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2481: u = 224419 + 2481*262144 = 650603683, B = 374747721490, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 374747721490 = 1 ∧ iter 118 3372729493409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374747721490 ↔ P 3372729493409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 614. -/
theorem cell17_meet : iter 91 374747721490 = iter 91 3372729493409 := by
  decide +kernel
/-- Cell 18 at j = 2481: u = 93347 + 2481*524288 = 1300851875, B = 749290680082, arrivals 157/119. -/
theorem cell18_arrivals :
    iter 157 749290680082 = 1 ∧ iter 119 6743616120737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749290680082 ↔ P 6743616120737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 749290680082 = iter 156 6743616120737 := by
  decide +kernel
/-- Cell 28 at j = 2481: u = 409824419 + 2481*452984832 = 1124265192611, B = 647576750944018, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 647576750944018 = 1 ∧ iter 162 5828190758496161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647576750944018 ↔ P 5828190758496161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 342267187331. -/
theorem cell28_meet : iter 41 647576750944018 = iter 41 5828190758496161 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2481: [0, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2858194 ≠ iter k 25723745 ∧
    iter k 187325247250 ≠ iter k 1685927225249 :=
  ⟨cell0_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2481
