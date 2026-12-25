set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 439.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 439, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 439 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 439.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ439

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










/-- Cell 0 at j = 439: u = 0 + 439*2 = 878, B = 505810, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 505810 = 1 ∧ iter 73 4552289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505810 ↔ P 4552289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 857. -/
theorem cell0_meet : iter 52 505810 = iter 52 4552289 := by
  decide +kernel
/-- Cell 1 at j = 439: u = 1 + 439*4 = 1757, B = 1012114, arrivals 58/109. -/
theorem cell1_arrivals :
    iter 58 1012114 = 1 ∧ iter 109 9109025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012114 ↔ P 9109025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1012114 ≠ iter k 9109025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 439: u = 7 + 439*8 = 3519, B = 2027026, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 2027026 = 1 ∧ iter 94 18243233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2027026 ↔ P 18243233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 32543. -/
theorem cell2_meet : iter 44 2027026 = iter 44 18243233 := by
  decide +kernel
/-- Cell 3 at j = 439: u = 11 + 439*16 = 7035, B = 4052242, arrivals 76/65. -/
theorem cell3_arrivals :
    iter 76 4052242 = 1 ∧ iter 65 36470177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4052242 ↔ P 36470177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4052242 ≠ iter k 36470177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 439: u = 19 + 439*32 = 14067, B = 8102674, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 8102674 = 1 ∧ iter 112 72924065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8102674 ↔ P 72924065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 9272. -/
theorem cell4_meet : iter 70 8102674 = iter 70 72924065 := by
  decide +kernel
/-- Cell 5 at j = 439: u = 3 + 439*64 = 28099, B = 16185106, arrivals 105/62. -/
theorem cell5_arrivals :
    iter 105 16185106 = 1 ∧ iter 62 145665953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16185106 ↔ P 145665953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16185106 ≠ iter k 145665953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 439: u = 99 + 439*128 = 56291, B = 32423698, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 32423698 = 1 ∧ iter 98 291813281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32423698 ↔ P 291813281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 2310896. -/
theorem cell6_meet : iter 26 32423698 = iter 26 291813281 := by
  decide +kernel
/-- Cell 7 at j = 439: u = 35 + 439*256 = 112419, B = 64753426, arrivals 210/153. -/
theorem cell7_arrivals :
    iter 210 64753426 = 1 ∧ iter 153 582780833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64753426 ↔ P 582780833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 64753426 ≠ iter k 582780833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 439: u = 419 + 439*512 = 225187, B = 129707794, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 129707794 = 1 ∧ iter 135 1167370145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129707794 ↔ P 1167370145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 111, value 236. -/
theorem cell8_meet : iter 111 129707794 = iter 111 1167370145 := by
  decide +kernel
/-- Cell 9 at j = 439: u = 675 + 439*1024 = 450211, B = 259321618, arrivals 117/128. -/
theorem cell9_arrivals :
    iter 117 259321618 = 1 ∧ iter 128 2333894561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259321618 ↔ P 2333894561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 259321618 ≠ iter k 2333894561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 439: u = 163 + 439*2048 = 899235, B = 517959442, arrivals 83/167. -/
theorem cell10_arrivals :
    iter 83 517959442 = 1 ∧ iter 167 4661634977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517959442 ↔ P 4661634977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 517959442 = iter 166 4661634977 := by
  decide +kernel
/-- Cell 11 at j = 439: u = 1187 + 439*4096 = 1799331, B = 1036414738, arrivals 168/138. -/
theorem cell11_arrivals :
    iter 168 1036414738 = 1 ∧ iter 138 9327732641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036414738 ↔ P 9327732641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 1036414738 = iter 167 9327732641 := by
  decide +kernel
/-- Cell 12 at j = 439: u = 7331 + 439*8192 = 3603619, B = 2075684626, arrivals 158/120. -/
theorem cell12_arrivals :
    iter 158 2075684626 = 1 ∧ iter 120 18681161633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2075684626 ↔ P 18681161633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 2075684626 = iter 157 18681161633 := by
  decide +kernel
/-- Cell 13 at j = 439: u = 3235 + 439*16384 = 7195811, B = 4144787218, arrivals 178/102. -/
theorem cell13_arrivals :
    iter 178 4144787218 = 1 ∧ iter 102 37303084961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4144787218 ↔ P 37303084961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 4144787218 = iter 177 37303084961 := by
  decide +kernel
/-- Cell 14 at j = 439: u = 11427 + 439*32768 = 14396579, B = 8292429586, arrivals 87/171. -/
theorem cell14_arrivals :
    iter 87 8292429586 = 1 ∧ iter 171 74631866273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8292429586 ↔ P 74631866273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 8292429586 = iter 170 74631866273 := by
  decide +kernel
/-- Cell 16 at j = 439: u = 27811 + 439*131072 = 57568419, B = 33159409426, arrivals 89/89. -/
theorem cell16_arrivals :
    iter 89 33159409426 = 1 ∧ iter 89 298434684833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33159409426 ↔ P 298434684833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 16247. -/
theorem cell16_meet : iter 59 33159409426 = iter 59 298434684833 := by
  decide +kernel
/-- Cell 17 at j = 439: u = 224419 + 439*262144 = 115305635, B = 66416045842, arrivals 106/144. -/
theorem cell17_arrivals :
    iter 106 66416045842 = 1 ∧ iter 144 597744412577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66416045842 ↔ P 597744412577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 66416045842 = iter 143 597744412577 := by
  decide +kernel
/-- Cell 18 at j = 439: u = 93347 + 439*524288 = 230255779, B = 132627328786, arrivals 164/175. -/
theorem cell18_arrivals :
    iter 164 132627328786 = 1 ∧ iter 175 1193645959073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132627328786 ↔ P 1193645959073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 132627328786 ≠ iter k 1193645959073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 439: u = 409824419 + 439*452984832 = 199270165667, B = 114779615424274, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 114779615424274 = 1 ∧ iter 188 1033016538818465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114779615424274 ↔ P 1033016538818465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 122, value 47. -/
theorem cell28_meet : iter 122 114779615424274 = iter 122 1033016538818465 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 439: [1, 3, 5, 7, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1012114 ≠ iter k 9109025 ∧
    iter k 4052242 ≠ iter k 36470177 ∧
    iter k 16185106 ≠ iter k 145665953 ∧
    iter k 64753426 ≠ iter k 582780833 ∧
    iter k 259321618 ≠ iter k 2333894561 ∧
    iter k 132627328786 ≠ iter k 1193645959073 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ439
