set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2450.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2450, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2450 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2450.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2450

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










/-- Cell 0 at j = 2450: u = 0 + 2450*2 = 4900, B = 2822482, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 2822482 = 1 ∧ iter 104 25402337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2822482 ↔ P 25402337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 67970. -/
theorem cell0_meet : iter 45 2822482 = iter 45 25402337 := by
  decide +kernel
/-- Cell 1 at j = 2450: u = 1 + 2450*4 = 9801, B = 5645458, arrivals 102/105. -/
theorem cell1_arrivals :
    iter 102 5645458 = 1 ∧ iter 105 50809121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5645458 ↔ P 50809121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5645458 ≠ iter k 50809121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2450: u = 7 + 2450*8 = 19607, B = 11293714, arrivals 60/122. -/
theorem cell2_arrivals :
    iter 60 11293714 = 1 ∧ iter 122 101643425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11293714 ↔ P 101643425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11293714 = iter 121 101643425 := by
  decide +kernel
/-- Cell 3 at j = 2450: u = 11 + 2450*16 = 39211, B = 22585618, arrivals 115/115. -/
theorem cell3_arrivals :
    iter 115 22585618 = 1 ∧ iter 115 203270561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22585618 ↔ P 203270561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 9200. -/
theorem cell3_meet : iter 81 22585618 = iter 81 203270561 := by
  decide +kernel
/-- Cell 4 at j = 2450: u = 19 + 2450*32 = 78419, B = 45169426, arrivals 59/108. -/
theorem cell4_arrivals :
    iter 59 45169426 = 1 ∧ iter 108 406524833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45169426 ↔ P 406524833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45169426 ≠ iter k 406524833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2450: u = 3 + 2450*64 = 156803, B = 90318610, arrivals 163/109. -/
theorem cell5_arrivals :
    iter 163 90318610 = 1 ∧ iter 109 812867489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90318610 ↔ P 812867489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 90318610 = iter 162 812867489 := by
  decide +kernel
/-- Cell 6 at j = 2450: u = 99 + 2450*128 = 313699, B = 180690706, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 180690706 = 1 ∧ iter 126 1626216353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180690706 ↔ P 1626216353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 17170868. -/
theorem cell6_meet : iter 24 180690706 = iter 24 1626216353 := by
  decide +kernel
/-- Cell 7 at j = 2450: u = 35 + 2450*256 = 627235, B = 361287442, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 361287442 = 1 ∧ iter 111 3251586977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361287442 ↔ P 3251586977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 82, value 911. -/
theorem cell7_meet : iter 82 361287442 = iter 82 3251586977 := by
  decide +kernel
/-- Cell 8 at j = 2450: u = 419 + 2450*512 = 1254819, B = 722775826, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 722775826 = 1 ∧ iter 177 6504982433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722775826 ↔ P 6504982433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 122106143. -/
theorem cell8_meet : iter 20 722775826 = iter 20 6504982433 := by
  decide +kernel
/-- Cell 9 at j = 2450: u = 675 + 2450*1024 = 2509475, B = 1445457682, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1445457682 = 1 ∧ iter 121 13009119137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1445457682 ↔ P 13009119137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 45786827. -/
theorem cell9_meet : iter 24 1445457682 = iter 24 13009119137 := by
  decide +kernel
/-- Cell 10 at j = 2450: u = 163 + 2450*2048 = 5017763, B = 2890231570, arrivals 114/114. -/
theorem cell10_arrivals :
    iter 114 2890231570 = 1 ∧ iter 114 26012084129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2890231570 ↔ P 26012084129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 8066. -/
theorem cell10_meet : iter 66 2890231570 = iter 66 26012084129 := by
  decide +kernel
/-- Cell 11 at j = 2450: u = 1187 + 2450*4096 = 10036387, B = 5780958994, arrivals 131/150. -/
theorem cell11_arrivals :
    iter 131 5780958994 = 1 ∧ iter 150 52028630945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5780958994 ↔ P 52028630945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5780958994 ≠ iter k 52028630945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2450: u = 7331 + 2450*8192 = 20077731, B = 11564773138, arrivals 132/181. -/
theorem cell12_arrivals :
    iter 132 11564773138 = 1 ∧ iter 181 104082958241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11564773138 ↔ P 104082958241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11564773138 ≠ iter k 104082958241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2450: u = 3235 + 2450*16384 = 40144035, B = 23122964242, arrivals 144/152. -/
theorem cell13_arrivals :
    iter 144 23122964242 = 1 ∧ iter 152 208106678177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23122964242 ↔ P 208106678177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 23122964242 = iter 151 208106678177 := by
  decide +kernel
/-- Cell 14 at j = 2450: u = 11427 + 2450*32768 = 80293027, B = 46248783634, arrivals 172/153. -/
theorem cell14_arrivals :
    iter 172 46248783634 = 1 ∧ iter 153 416239052705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46248783634 ↔ P 416239052705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46248783634 ≠ iter k 416239052705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2450: u = 27811 + 2450*131072 = 321154211, B = 184984825618, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 184984825618 = 1 ∧ iter 185 1664863430561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184984825618 ↔ P 1664863430561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 206003126. -/
theorem cell16_meet : iter 32 184984825618 = iter 32 1664863430561 := by
  decide +kernel
/-- Cell 17 at j = 2450: u = 224419 + 2450*262144 = 642477219, B = 370066878226, arrivals 137/140. -/
theorem cell17_arrivals :
    iter 137 370066878226 = 1 ∧ iter 140 3330601904033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370066878226 ↔ P 3330601904033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 370066878226 ≠ iter k 3330601904033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2450: u = 93347 + 2450*524288 = 1284598947, B = 739928993554, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 739928993554 = 1 ∧ iter 157 6659360941985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739928993554 ↔ P 6659360941985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 164986289. -/
theorem cell18_meet : iter 47 739928993554 = iter 47 6659360941985 := by
  decide +kernel
/-- Cell 28 at j = 2450: u = 409824419 + 2450*452984832 = 1110222662819, B = 639488253783826, arrivals 257/181. -/
theorem cell28_arrivals :
    iter 257 639488253783826 = 1 ∧ iter 181 5755394284054433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639488253783826 ↔ P 5755394284054433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 639488253783826 = iter 256 5755394284054433 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2450: [1, 4, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5645458 ≠ iter k 50809121 ∧
    iter k 45169426 ≠ iter k 406524833 ∧
    iter k 5780958994 ≠ iter k 52028630945 ∧
    iter k 11564773138 ≠ iter k 104082958241 ∧
    iter k 46248783634 ≠ iter k 416239052705 ∧
    iter k 370066878226 ≠ iter k 3330601904033 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2450
