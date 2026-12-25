set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1229.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1229, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1229 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1229.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1229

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










/-- Cell 0 at j = 1229: u = 0 + 1229*2 = 2458, B = 1415890, arrivals 73/176. -/
theorem cell0_arrivals :
    iter 73 1415890 = 1 ∧ iter 176 12743009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1415890 ↔ P 12743009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1415890 ≠ iter k 12743009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1229: u = 1 + 1229*4 = 4917, B = 2832274, arrivals 101/93. -/
theorem cell1_arrivals :
    iter 101 2832274 = 1 ∧ iter 93 25490465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2832274 ↔ P 25490465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 2832274 = iter 100 25490465 := by
  decide +kernel
/-- Cell 2 at j = 1229: u = 7 + 1229*8 = 9839, B = 5667346, arrivals 132/102. -/
theorem cell2_arrivals :
    iter 132 5667346 = 1 ∧ iter 102 51006113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5667346 ↔ P 51006113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5667346 = iter 131 51006113 := by
  decide +kernel
/-- Cell 3 at j = 1229: u = 11 + 1229*16 = 19675, B = 11332882, arrivals 76/160. -/
theorem cell3_arrivals :
    iter 76 11332882 = 1 ∧ iter 160 101995937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11332882 ↔ P 101995937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 11332882 = iter 159 101995937 := by
  decide +kernel
/-- Cell 4 at j = 1229: u = 19 + 1229*32 = 39347, B = 22663954, arrivals 324/123. -/
theorem cell4_arrivals :
    iter 324 22663954 = 1 ∧ iter 123 203975585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22663954 ↔ P 203975585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22663954 ≠ iter k 203975585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1229: u = 3 + 1229*64 = 78659, B = 45307666, arrivals 105/143. -/
theorem cell5_arrivals :
    iter 105 45307666 = 1 ∧ iter 143 407768993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45307666 ↔ P 407768993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 45307666 = iter 142 407768993 := by
  decide +kernel
/-- Cell 6 at j = 1229: u = 99 + 1229*128 = 157411, B = 90668818, arrivals 98/136. -/
theorem cell6_arrivals :
    iter 98 90668818 = 1 ∧ iter 136 816019361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90668818 ↔ P 816019361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 90668818 = iter 135 816019361 := by
  decide +kernel
/-- Cell 7 at j = 1229: u = 35 + 1229*256 = 314659, B = 181243666, arrivals 156/107. -/
theorem cell7_arrivals :
    iter 156 181243666 = 1 ∧ iter 107 1631192993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181243666 ↔ P 1631192993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 181243666 ≠ iter k 1631192993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1229: u = 419 + 1229*512 = 629667, B = 362688274, arrivals 100/138. -/
theorem cell8_arrivals :
    iter 100 362688274 = 1 ∧ iter 138 3264194465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362688274 ↔ P 3264194465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 362688274 = iter 137 3264194465 := by
  decide +kernel
/-- Cell 9 at j = 1229: u = 675 + 1229*1024 = 1259171, B = 725282578, arrivals 109/166. -/
theorem cell9_arrivals :
    iter 109 725282578 = 1 ∧ iter 166 6527543201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725282578 ↔ P 6527543201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 725282578 ≠ iter k 6527543201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1229: u = 163 + 1229*2048 = 2517155, B = 1449881362, arrivals 186/289. -/
theorem cell10_arrivals :
    iter 186 1449881362 = 1 ∧ iter 289 13048932257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1449881362 ↔ P 13048932257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1449881362 ≠ iter k 13048932257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1229: u = 1187 + 1229*4096 = 5035171, B = 2900258578, arrivals 84/149. -/
theorem cell11_arrivals :
    iter 84 2900258578 = 1 ∧ iter 149 26102327201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2900258578 ↔ P 26102327201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2900258578 ≠ iter k 26102327201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1229: u = 7331 + 1229*8192 = 10075299, B = 5803372306, arrivals 112/169. -/
theorem cell12_arrivals :
    iter 112 5803372306 = 1 ∧ iter 169 52230350753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5803372306 ↔ P 52230350753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5803372306 ≠ iter k 52230350753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1229: u = 3235 + 1229*16384 = 20139171, B = 11600162578, arrivals 113/227. -/
theorem cell13_arrivals :
    iter 113 11600162578 = 1 ∧ iter 227 104401463201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11600162578 ↔ P 104401463201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 11600162578 = iter 226 104401463201 := by
  decide +kernel
/-- Cell 14 at j = 1229: u = 11427 + 1229*32768 = 40283299, B = 23203180306, arrivals 106/274. -/
theorem cell14_arrivals :
    iter 106 23203180306 = 1 ∧ iter 274 208828622753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23203180306 ↔ P 208828622753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 273, value 2. -/
theorem cell14_meet : iter 273 23203180306 = iter 273 208828622753 := by
  decide +kernel
/-- Cell 16 at j = 1229: u = 27811 + 1229*131072 = 161115299, B = 92802412306, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 92802412306 = 1 ∧ iter 116 835221710753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92802412306 ↔ P 835221710753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 48554. -/
theorem cell16_meet : iter 70 92802412306 = iter 70 835221710753 := by
  decide +kernel
/-- Cell 17 at j = 1229: u = 224419 + 1229*262144 = 322399395, B = 185702051602, arrivals 147/155. -/
theorem cell17_arrivals :
    iter 147 185702051602 = 1 ∧ iter 155 1671318464417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185702051602 ↔ P 1671318464417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 185702051602 = iter 154 1671318464417 := by
  decide +kernel
/-- Cell 18 at j = 1229: u = 93347 + 1229*524288 = 644443299, B = 371199340306, arrivals 194/232. -/
theorem cell18_arrivals :
    iter 194 371199340306 = 1 ∧ iter 232 3340794062753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371199340306 ↔ P 3340794062753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 371199340306 = iter 231 3340794062753 := by
  decide +kernel
/-- Cell 28 at j = 1229: u = 409824419 + 1229*452984832 = 557128182947, B = 320905833377554, arrivals 161/191. -/
theorem cell28_arrivals :
    iter 161 320905833377554 = 1 ∧ iter 191 2888152500397985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320905833377554 ↔ P 2888152500397985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 320905833377554 = iter 190 2888152500397985 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1229: [0, 4, 7, 9, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1415890 ≠ iter k 12743009 ∧
    iter k 22663954 ≠ iter k 203975585 ∧
    iter k 181243666 ≠ iter k 1631192993 ∧
    iter k 725282578 ≠ iter k 6527543201 ∧
    iter k 1449881362 ≠ iter k 13048932257 ∧
    iter k 2900258578 ≠ iter k 26102327201 ∧
    iter k 5803372306 ≠ iter k 52230350753 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1229
