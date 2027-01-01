set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3956.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3956, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3956 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3956.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3956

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










/-- Cell 0 at j = 3956: u = 0 + 3956*2 = 7912, B = 4557394, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4557394 = 1 ∧ iter 127 41016545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4557394 ↔ P 41016545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 54875. -/
theorem cell0_meet : iter 46 4557394 = iter 46 41016545 := by
  decide +kernel
/-- Cell 1 at j = 3956: u = 1 + 3956*4 = 15825, B = 9115282, arrivals 120/166. -/
theorem cell1_arrivals :
    iter 120 9115282 = 1 ∧ iter 166 82037537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9115282 ↔ P 82037537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9115282 = iter 165 82037537 := by
  decide +kernel
/-- Cell 2 at j = 3956: u = 7 + 3956*8 = 31655, B = 18233362, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 18233362 = 1 ∧ iter 110 164100257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18233362 ↔ P 164100257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 3951767. -/
theorem cell2_meet : iter 45 18233362 = iter 45 164100257 := by
  decide +kernel
/-- Cell 3 at j = 3956: u = 11 + 3956*16 = 63307, B = 36464914, arrivals 95/233. -/
theorem cell3_arrivals :
    iter 95 36464914 = 1 ∧ iter 233 328184225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36464914 ↔ P 328184225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 232, value 2. -/
theorem cell3_meet : iter 232 36464914 = iter 232 328184225 := by
  decide +kernel
/-- Cell 4 at j = 3956: u = 19 + 3956*32 = 126611, B = 72928018, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 72928018 = 1 ∧ iter 131 656352161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72928018 ↔ P 656352161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 2923715. -/
theorem cell4_meet : iter 30 72928018 = iter 30 656352161 := by
  decide +kernel
/-- Cell 5 at j = 3956: u = 3 + 3956*64 = 253187, B = 145835794, arrivals 197/94. -/
theorem cell5_arrivals :
    iter 197 145835794 = 1 ∧ iter 94 1312522145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145835794 ↔ P 1312522145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145835794 ≠ iter k 1312522145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3956: u = 99 + 3956*128 = 506467, B = 291725074, arrivals 147/98. -/
theorem cell6_arrivals :
    iter 147 291725074 = 1 ∧ iter 98 2625525665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291725074 ↔ P 2625525665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 291725074 ≠ iter k 2625525665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3956: u = 35 + 3956*256 = 1012771, B = 583356178, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 583356178 = 1 ∧ iter 126 5250205601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583356178 ↔ P 5250205601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58401488. -/
theorem cell7_meet : iter 16 583356178 = iter 16 5250205601 := by
  decide +kernel
/-- Cell 8 at j = 3956: u = 419 + 3956*512 = 2025891, B = 1166913298, arrivals 149/135. -/
theorem cell8_arrivals :
    iter 149 1166913298 = 1 ∧ iter 135 10502219681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166913298 ↔ P 10502219681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 1166913298 = iter 148 10502219681 := by
  decide +kernel
/-- Cell 9 at j = 3956: u = 675 + 3956*1024 = 4051619, B = 2333732626, arrivals 185/150. -/
theorem cell9_arrivals :
    iter 185 2333732626 = 1 ∧ iter 150 21003593633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2333732626 ↔ P 21003593633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2333732626 ≠ iter k 21003593633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3956: u = 163 + 3956*2048 = 8102051, B = 4666781458, arrivals 118/278. -/
theorem cell10_arrivals :
    iter 118 4666781458 = 1 ∧ iter 278 42001033121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4666781458 ↔ P 42001033121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 277, value 2. -/
theorem cell10_meet : iter 277 4666781458 = iter 277 42001033121 := by
  decide +kernel
/-- Cell 11 at j = 3956: u = 1187 + 3956*4096 = 16204963, B = 9334058770, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9334058770 = 1 ∧ iter 176 84006528929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9334058770 ↔ P 84006528929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 98556311. -/
theorem cell11_meet : iter 24 9334058770 = iter 24 84006528929 := by
  decide +kernel
/-- Cell 12 at j = 3956: u = 7331 + 3956*8192 = 32414883, B = 18670972690, arrivals 131/153. -/
theorem cell12_arrivals :
    iter 131 18670972690 = 1 ∧ iter 153 168038754209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18670972690 ↔ P 168038754209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 18670972690 = iter 152 168038754209 := by
  decide +kernel
/-- Cell 13 at j = 3956: u = 3235 + 3956*16384 = 64818339, B = 37335363346, arrivals 281/281. -/
theorem cell13_arrivals :
    iter 281 37335363346 = 1 ∧ iter 281 336018270113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37335363346 ↔ P 336018270113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 1307. -/
theorem cell13_meet : iter 169 37335363346 = iter 169 336018270113 := by
  decide +kernel
/-- Cell 14 at j = 3956: u = 11427 + 3956*32768 = 129641635, B = 74673581842, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 74673581842 = 1 ∧ iter 179 672062236577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74673581842 ↔ P 672062236577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 8354. -/
theorem cell14_meet : iter 96 74673581842 = iter 96 672062236577 := by
  decide +kernel
/-- Cell 16 at j = 3956: u = 27811 + 3956*131072 = 518548643, B = 298684018450, arrivals 246/246. -/
theorem cell16_arrivals :
    iter 246 298684018450 = 1 ∧ iter 246 2688156166049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298684018450 ↔ P 2688156166049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 6113. -/
theorem cell16_meet : iter 146 298684018450 = iter 146 2688156166049 := by
  decide +kernel
/-- Cell 17 at j = 3956: u = 224419 + 3956*262144 = 1037266083, B = 597465263890, arrivals 212/190. -/
theorem cell17_arrivals :
    iter 212 597465263890 = 1 ∧ iter 190 5377187375009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597465263890 ↔ P 5377187375009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 597465263890 = iter 211 5377187375009 := by
  decide +kernel
/-- Cell 18 at j = 3956: u = 93347 + 3956*524288 = 2074176675, B = 1194725764882, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 1194725764882 = 1 ∧ iter 145 10752531883937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194725764882 ↔ P 10752531883937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 2500274. -/
theorem cell18_meet : iter 68 1194725764882 = iter 68 10752531883937 := by
  decide +kernel
/-- Cell 28 at j = 3956: u = 409824419 + 3956*452984832 = 1792417819811, B = 1032432664211218, arrivals 337/215. -/
theorem cell28_arrivals :
    iter 337 1032432664211218 = 1 ∧ iter 215 9291893977900961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032432664211218 ↔ P 9291893977900961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 336, value 2. -/
theorem cell28_meet : iter 336 1032432664211218 = iter 336 9291893977900961 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3956: [5, 6, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 145835794 ≠ iter k 1312522145 ∧
    iter k 291725074 ≠ iter k 2625525665 ∧
    iter k 2333732626 ≠ iter k 21003593633 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ3956
