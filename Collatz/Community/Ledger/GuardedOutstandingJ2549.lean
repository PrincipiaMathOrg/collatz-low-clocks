set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2549.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2549, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2549 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2549.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2549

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










/-- Cell 0 at j = 2549: u = 0 + 2549*2 = 5098, B = 2936530, arrivals 93/147. -/
theorem cell0_arrivals :
    iter 93 2936530 = 1 ∧ iter 147 26428769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2936530 ↔ P 26428769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 2936530 = iter 146 26428769 := by
  decide +kernel
/-- Cell 1 at j = 2549: u = 1 + 2549*4 = 10197, B = 5873554, arrivals 102/129. -/
theorem cell1_arrivals :
    iter 102 5873554 = 1 ∧ iter 129 52861985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5873554 ↔ P 52861985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5873554 ≠ iter k 52861985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2549: u = 7 + 2549*8 = 20399, B = 11749906, arrivals 130/187. -/
theorem cell2_arrivals :
    iter 130 11749906 = 1 ∧ iter 187 105749153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11749906 ↔ P 105749153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11749906 ≠ iter k 105749153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2549: u = 11 + 2549*16 = 40795, B = 23498002, arrivals 131/104. -/
theorem cell3_arrivals :
    iter 131 23498002 = 1 ∧ iter 104 211482017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23498002 ↔ P 211482017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23498002 ≠ iter k 211482017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2549: u = 19 + 2549*32 = 81587, B = 46994194, arrivals 143/143. -/
theorem cell4_arrivals :
    iter 143 46994194 = 1 ∧ iter 143 422947745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46994194 ↔ P 422947745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 176627. -/
theorem cell4_meet : iter 35 46994194 = iter 35 422947745 := by
  decide +kernel
/-- Cell 5 at j = 2549: u = 3 + 2549*64 = 163139, B = 93968146, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 93968146 = 1 ∧ iter 152 845713313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93968146 ↔ P 845713313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 11906273. -/
theorem cell5_meet : iter 22 93968146 = iter 22 845713313 := by
  decide +kernel
/-- Cell 6 at j = 2549: u = 99 + 2549*128 = 326371, B = 187989778, arrivals 191/137. -/
theorem cell6_arrivals :
    iter 191 187989778 = 1 ∧ iter 137 1691908001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187989778 ↔ P 1691908001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 187989778 = iter 190 1691908001 := by
  decide +kernel
/-- Cell 7 at j = 2549: u = 35 + 2549*256 = 652579, B = 375885586, arrivals 154/119. -/
theorem cell7_arrivals :
    iter 154 375885586 = 1 ∧ iter 119 3382970273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375885586 ↔ P 3382970273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 375885586 ≠ iter k 3382970273 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2549: u = 419 + 2549*512 = 1305507, B = 751972114, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 751972114 = 1 ∧ iter 139 6767749025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751972114 ↔ P 6767749025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 47639468. -/
theorem cell8_meet : iter 23 751972114 = iter 23 6767749025 := by
  decide +kernel
/-- Cell 9 at j = 2549: u = 675 + 2549*1024 = 2610851, B = 1503850258, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1503850258 = 1 ∧ iter 148 13534652321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1503850258 ↔ P 13534652321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 71454737. -/
theorem cell9_meet : iter 25 1503850258 = iter 25 13534652321 := by
  decide +kernel
/-- Cell 10 at j = 2549: u = 163 + 2549*2048 = 5220515, B = 3007016722, arrivals 122/141. -/
theorem cell10_arrivals :
    iter 122 3007016722 = 1 ∧ iter 141 27063150497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3007016722 ↔ P 27063150497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3007016722 ≠ iter k 27063150497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2549: u = 1187 + 2549*4096 = 10441891, B = 6014529298, arrivals 196/112. -/
theorem cell11_arrivals :
    iter 196 6014529298 = 1 ∧ iter 112 54130763681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6014529298 ↔ P 54130763681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 6014529298 = iter 195 54130763681 := by
  decide +kernel
/-- Cell 12 at j = 2549: u = 7331 + 2549*8192 = 20888739, B = 12031913746, arrivals 140/143. -/
theorem cell12_arrivals :
    iter 140 12031913746 = 1 ∧ iter 143 108287223713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12031913746 ↔ P 108287223713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12031913746 ≠ iter k 108287223713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2549: u = 3235 + 2549*16384 = 41766051, B = 24057245458, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 24057245458 = 1 ∧ iter 114 216515209121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24057245458 ↔ P 216515209121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 78, value 443. -/
theorem cell13_meet : iter 78 24057245458 = iter 78 216515209121 := by
  decide +kernel
/-- Cell 14 at j = 2549: u = 11427 + 2549*32768 = 83537059, B = 48117346066, arrivals 199/199. -/
theorem cell14_arrivals :
    iter 199 48117346066 = 1 ∧ iter 199 433056114593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48117346066 ↔ P 433056114593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 7152671. -/
theorem cell14_meet : iter 46 48117346066 = iter 46 433056114593 := by
  decide +kernel
/-- Cell 16 at j = 2549: u = 27811 + 2549*131072 = 334130339, B = 192459075346, arrivals 117/266. -/
theorem cell16_arrivals :
    iter 117 192459075346 = 1 ∧ iter 266 1732131678113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192459075346 ↔ P 1732131678113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 192459075346 ≠ iter k 1732131678113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2549: u = 224419 + 2549*262144 = 668429475, B = 385015377682, arrivals 164/267. -/
theorem cell17_arrivals :
    iter 164 385015377682 = 1 ∧ iter 267 3465138399137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385015377682 ↔ P 3465138399137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 385015377682 ≠ iter k 3465138399137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2549: u = 93347 + 2549*524288 = 1336503459, B = 769825992466, arrivals 146/203. -/
theorem cell18_arrivals :
    iter 146 769825992466 = 1 ∧ iter 203 6928433932193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769825992466 ↔ P 6928433932193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 769825992466 ≠ iter k 6928433932193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2549: u = 409824419 + 2549*452984832 = 1155068161187, B = 665319260843794, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 665319260843794 = 1 ∧ iter 170 5987873347594145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665319260843794 ↔ P 5987873347594145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 29303727545. -/
theorem cell28_meet : iter 43 665319260843794 = iter 43 5987873347594145 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2549: [1, 2, 3, 7, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5873554 ≠ iter k 52861985 ∧
    iter k 11749906 ≠ iter k 105749153 ∧
    iter k 23498002 ≠ iter k 211482017 ∧
    iter k 375885586 ≠ iter k 3382970273 ∧
    iter k 3007016722 ≠ iter k 27063150497 ∧
    iter k 12031913746 ≠ iter k 108287223713 ∧
    iter k 192459075346 ≠ iter k 1732131678113 ∧
    iter k 385015377682 ≠ iter k 3465138399137 ∧
    iter k 769825992466 ≠ iter k 6928433932193 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2549
