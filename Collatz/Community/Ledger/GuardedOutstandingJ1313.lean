set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1313.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1313, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1313 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1313.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1313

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










/-- Cell 0 at j = 1313: u = 0 + 1313*2 = 2626, B = 1512658, arrivals 89/141. -/
theorem cell0_arrivals :
    iter 89 1512658 = 1 ∧ iter 141 13613921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1512658 ↔ P 13613921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1512658 = iter 140 13613921 := by
  decide +kernel
/-- Cell 1 at j = 1313: u = 1 + 1313*4 = 5253, B = 3025810, arrivals 82/147. -/
theorem cell1_arrivals :
    iter 82 3025810 = 1 ∧ iter 147 27232289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3025810 ↔ P 27232289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3025810 ≠ iter k 27232289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1313: u = 7 + 1313*8 = 10511, B = 6054418, arrivals 83/121. -/
theorem cell2_arrivals :
    iter 83 6054418 = 1 ∧ iter 121 54489761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6054418 ↔ P 54489761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 6054418 = iter 120 54489761 := by
  decide +kernel
/-- Cell 3 at j = 1313: u = 11 + 1313*16 = 21019, B = 12107026, arrivals 149/95. -/
theorem cell3_arrivals :
    iter 149 12107026 = 1 ∧ iter 95 108963233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12107026 ↔ P 108963233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 12107026 = iter 148 108963233 := by
  decide +kernel
/-- Cell 4 at j = 1313: u = 19 + 1313*32 = 42035, B = 24212242, arrivals 96/93. -/
theorem cell4_arrivals :
    iter 96 24212242 = 1 ∧ iter 93 217910177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24212242 ↔ P 217910177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24212242 ≠ iter k 217910177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1313: u = 3 + 1313*64 = 84035, B = 48404242, arrivals 67/113. -/
theorem cell5_arrivals :
    iter 67 48404242 = 1 ∧ iter 113 435638177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48404242 ↔ P 435638177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 48404242 = iter 112 435638177 := by
  decide +kernel
/-- Cell 6 at j = 1313: u = 99 + 1313*128 = 168163, B = 96861970, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 96861970 = 1 ∧ iter 152 871757729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96861970 ↔ P 871757729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 2301176. -/
theorem cell6_meet : iter 26 96861970 = iter 26 871757729 := by
  decide +kernel
/-- Cell 7 at j = 1313: u = 35 + 1313*256 = 336163, B = 193629970, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 193629970 = 1 ∧ iter 96 1742669729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193629970 ↔ P 1742669729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 29077292. -/
theorem cell7_meet : iter 17 193629970 = iter 17 1742669729 := by
  decide +kernel
/-- Cell 8 at j = 1313: u = 419 + 1313*512 = 672675, B = 387460882, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 387460882 = 1 ∧ iter 100 3487147937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387460882 ↔ P 3487147937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 49093391. -/
theorem cell8_meet : iter 22 387460882 = iter 22 3487147937 := by
  decide +kernel
/-- Cell 9 at j = 1313: u = 675 + 1313*1024 = 1345187, B = 774827794, arrivals 136/128. -/
theorem cell9_arrivals :
    iter 136 774827794 = 1 ∧ iter 128 6973450145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774827794 ↔ P 6973450145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 774827794 = iter 135 6973450145 := by
  decide +kernel
/-- Cell 10 at j = 1313: u = 163 + 1313*2048 = 2689187, B = 1548971794, arrivals 156/175. -/
theorem cell10_arrivals :
    iter 156 1548971794 = 1 ∧ iter 175 13940746145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1548971794 ↔ P 13940746145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1548971794 ≠ iter k 13940746145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1313: u = 1187 + 1313*4096 = 5379235, B = 3098439442, arrivals 119/279. -/
theorem cell11_arrivals :
    iter 119 3098439442 = 1 ∧ iter 279 27885954977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3098439442 ↔ P 27885954977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 278, value 2. -/
theorem cell11_meet : iter 278 3098439442 = iter 278 27885954977 := by
  decide +kernel
/-- Cell 12 at j = 1313: u = 7331 + 1313*8192 = 10763427, B = 6199734034, arrivals 101/261. -/
theorem cell12_arrivals :
    iter 101 6199734034 = 1 ∧ iter 261 55797606305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6199734034 ↔ P 55797606305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 260, value 2. -/
theorem cell12_meet : iter 260 6199734034 = iter 260 55797606305 := by
  decide +kernel
/-- Cell 13 at j = 1313: u = 3235 + 1313*16384 = 21515427, B = 12392886034, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 12392886034 = 1 ∧ iter 121 111535974305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12392886034 ↔ P 111535974305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 5546. -/
theorem cell13_meet : iter 94 12392886034 = iter 94 111535974305 := by
  decide +kernel
/-- Cell 14 at j = 1313: u = 11427 + 1313*32768 = 43035811, B = 24788627218, arrivals 95/155. -/
theorem cell14_arrivals :
    iter 95 24788627218 = 1 ∧ iter 155 223097644961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24788627218 ↔ P 223097644961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 24788627218 = iter 154 223097644961 := by
  decide +kernel
/-- Cell 16 at j = 1313: u = 27811 + 1313*131072 = 172125347, B = 99144199954, arrivals 135/124. -/
theorem cell16_arrivals :
    iter 135 99144199954 = 1 ∧ iter 124 892297799585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99144199954 ↔ P 892297799585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 99144199954 ≠ iter k 892297799585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1313: u = 224419 + 1313*262144 = 344419491, B = 198385626898, arrivals 109/109. -/
theorem cell17_arrivals :
    iter 109 198385626898 = 1 ∧ iter 109 1785470642081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198385626898 ↔ P 1785470642081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 3883475. -/
theorem cell17_meet : iter 41 198385626898 = iter 41 1785470642081 := by
  decide +kernel
/-- Cell 18 at j = 1313: u = 93347 + 1313*524288 = 688483491, B = 396566490898, arrivals 248/183. -/
theorem cell18_arrivals :
    iter 248 396566490898 = 1 ∧ iter 183 3569098418081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396566490898 ↔ P 3569098418081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 396566490898 ≠ iter k 3569098418081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1313: u = 409824419 + 1313*452984832 = 595178908835, B = 342823051489042, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 342823051489042 = 1 ∧ iter 180 3085407463401377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342823051489042 ↔ P 3085407463401377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 145, value 173162. -/
theorem cell28_meet : iter 145 342823051489042 = iter 145 3085407463401377 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1313: [1, 4, 10, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3025810 ≠ iter k 27232289 ∧
    iter k 24212242 ≠ iter k 217910177 ∧
    iter k 1548971794 ≠ iter k 13940746145 ∧
    iter k 99144199954 ≠ iter k 892297799585 ∧
    iter k 396566490898 ≠ iter k 3569098418081 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1313
