set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3933.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3933, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3933 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3933.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3933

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










/-- Cell 0 at j = 3933: u = 0 + 3933*2 = 7866, B = 4530898, arrivals 138/127. -/
theorem cell0_arrivals :
    iter 138 4530898 = 1 ∧ iter 127 40778081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4530898 ↔ P 40778081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4530898 ≠ iter k 40778081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3933: u = 1 + 3933*4 = 15733, B = 9062290, arrivals 139/128. -/
theorem cell1_arrivals :
    iter 139 9062290 = 1 ∧ iter 128 81560609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9062290 ↔ P 81560609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9062290 ≠ iter k 81560609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3933: u = 7 + 3933*8 = 31471, B = 18127378, arrivals 140/102. -/
theorem cell2_arrivals :
    iter 140 18127378 = 1 ∧ iter 102 163146401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18127378 ↔ P 163146401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 18127378 = iter 139 163146401 := by
  decide +kernel
/-- Cell 3 at j = 3933: u = 11 + 3933*16 = 62939, B = 36252946, arrivals 122/130. -/
theorem cell3_arrivals :
    iter 122 36252946 = 1 ∧ iter 130 326276513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36252946 ↔ P 326276513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 36252946 = iter 129 326276513 := by
  decide +kernel
/-- Cell 4 at j = 3933: u = 19 + 3933*32 = 125875, B = 72504082, arrivals 93/234. -/
theorem cell4_arrivals :
    iter 93 72504082 = 1 ∧ iter 234 652536737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72504082 ↔ P 652536737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72504082 ≠ iter k 652536737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3933: u = 3 + 3933*64 = 251715, B = 144987922, arrivals 151/105. -/
theorem cell5_arrivals :
    iter 151 144987922 = 1 ∧ iter 105 1304891297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144987922 ↔ P 1304891297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 144987922 = iter 150 1304891297 := by
  decide +kernel
/-- Cell 6 at j = 3933: u = 99 + 3933*128 = 503523, B = 290029330, arrivals 255/255. -/
theorem cell6_arrivals :
    iter 255 290029330 = 1 ∧ iter 255 2610263969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290029330 ↔ P 2610263969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 176590955. -/
theorem cell6_meet : iter 34 290029330 = iter 34 2610263969 := by
  decide +kernel
/-- Cell 7 at j = 3933: u = 35 + 3933*256 = 1006883, B = 579964690, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 579964690 = 1 ∧ iter 145 5219682209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579964690 ↔ P 5219682209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 4592792. -/
theorem cell7_meet : iter 26 579964690 = iter 26 5219682209 := by
  decide +kernel
/-- Cell 8 at j = 3933: u = 419 + 3933*512 = 2014115, B = 1160130322, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1160130322 = 1 ∧ iter 154 10441172897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160130322 ↔ P 10441172897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 15503357. -/
theorem cell8_meet : iter 30 1160130322 = iter 30 10441172897 := by
  decide +kernel
/-- Cell 9 at j = 3933: u = 675 + 3933*1024 = 4028067, B = 2320166674, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2320166674 = 1 ∧ iter 109 20881500065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2320166674 ↔ P 20881500065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 3104048. -/
theorem cell9_meet : iter 46 2320166674 = iter 46 20881500065 := by
  decide +kernel
/-- Cell 10 at j = 3933: u = 163 + 3933*2048 = 8054947, B = 4639649554, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 4639649554 = 1 ∧ iter 137 41756845985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4639649554 ↔ P 41756845985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 20738. -/
theorem cell10_meet : iter 78 4639649554 = iter 78 41756845985 := by
  decide +kernel
/-- Cell 11 at j = 3933: u = 1187 + 3933*4096 = 16110755, B = 9279794962, arrivals 187/138. -/
theorem cell11_arrivals :
    iter 187 9279794962 = 1 ∧ iter 138 83518154657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9279794962 ↔ P 83518154657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9279794962 ≠ iter k 83518154657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3933: u = 7331 + 3933*8192 = 32226467, B = 18562445074, arrivals 123/158. -/
theorem cell12_arrivals :
    iter 123 18562445074 = 1 ∧ iter 158 167062005665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18562445074 ↔ P 167062005665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18562445074 ≠ iter k 167062005665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3933: u = 3235 + 3933*16384 = 64441507, B = 37118308114, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 37118308114 = 1 ∧ iter 197 334064773025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37118308114 ↔ P 334064773025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 1104779. -/
theorem cell13_meet : iter 61 37118308114 = iter 61 334064773025 := by
  decide +kernel
/-- Cell 14 at j = 3933: u = 11427 + 3933*32768 = 128887971, B = 74239471378, arrivals 160/141. -/
theorem cell14_arrivals :
    iter 160 74239471378 = 1 ∧ iter 141 668155242401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74239471378 ↔ P 668155242401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74239471378 ≠ iter k 668155242401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3933: u = 27811 + 3933*131072 = 515533987, B = 296947576594, arrivals 116/154. -/
theorem cell16_arrivals :
    iter 116 296947576594 = 1 ∧ iter 154 2672528189345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296947576594 ↔ P 2672528189345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 296947576594 = iter 153 2672528189345 := by
  decide +kernel
/-- Cell 17 at j = 3933: u = 224419 + 3933*262144 = 1031236771, B = 593992380178, arrivals 117/109. -/
theorem cell17_arrivals :
    iter 117 593992380178 = 1 ∧ iter 109 5345931421601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593992380178 ↔ P 5345931421601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 2. -/
theorem cell17_meet : iter 116 593992380178 = iter 116 5345931421601 := by
  decide +kernel
/-- Cell 18 at j = 3933: u = 93347 + 3933*524288 = 2062118051, B = 1187779997458, arrivals 156/248. -/
theorem cell18_arrivals :
    iter 156 1187779997458 = 1 ∧ iter 248 10690019977121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187779997458 ↔ P 10690019977121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1187779997458 = iter 247 10690019977121 := by
  decide +kernel
/-- Cell 28 at j = 3933: u = 409824419 + 3933*452984832 = 1781999168675, B = 1026431521156882, arrivals 318/318. -/
theorem cell28_arrivals :
    iter 318 1026431521156882 = 1 ∧ iter 318 9237883690411937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026431521156882 ↔ P 9237883690411937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 51553768070. -/
theorem cell28_meet : iter 65 1026431521156882 = iter 65 9237883690411937 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3933: [0, 1, 4, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4530898 ≠ iter k 40778081 ∧
    iter k 9062290 ≠ iter k 81560609 ∧
    iter k 72504082 ≠ iter k 652536737 ∧
    iter k 9279794962 ≠ iter k 83518154657 ∧
    iter k 18562445074 ≠ iter k 167062005665 ∧
    iter k 74239471378 ≠ iter k 668155242401 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3933
