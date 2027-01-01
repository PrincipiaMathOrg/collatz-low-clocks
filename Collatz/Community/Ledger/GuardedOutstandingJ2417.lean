set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2417.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2417, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2417 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2417.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2417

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










/-- Cell 0 at j = 2417: u = 0 + 2417*2 = 4834, B = 2784466, arrivals 131/77. -/
theorem cell0_arrivals :
    iter 131 2784466 = 1 ∧ iter 77 25060193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2784466 ↔ P 25060193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2784466 = iter 130 25060193 := by
  decide +kernel
/-- Cell 1 at j = 2417: u = 1 + 2417*4 = 9669, B = 5569426, arrivals 94/121. -/
theorem cell1_arrivals :
    iter 94 5569426 = 1 ∧ iter 121 50124833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5569426 ↔ P 50124833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5569426 ≠ iter k 50124833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2417: u = 7 + 2417*8 = 19343, B = 11141650, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 11141650 = 1 ∧ iter 79 100274849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11141650 ↔ P 100274849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 3980. -/
theorem cell2_meet : iter 59 11141650 = iter 59 100274849 := by
  decide +kernel
/-- Cell 3 at j = 2417: u = 11 + 2417*16 = 38683, B = 22281490, arrivals 96/161. -/
theorem cell3_arrivals :
    iter 96 22281490 = 1 ∧ iter 161 200533409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22281490 ↔ P 200533409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22281490 ≠ iter k 200533409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2417: u = 19 + 2417*32 = 77363, B = 44561170, arrivals 143/154. -/
theorem cell4_arrivals :
    iter 143 44561170 = 1 ∧ iter 154 401050529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44561170 ↔ P 401050529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44561170 ≠ iter k 401050529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2417: u = 3 + 2417*64 = 154691, B = 89102098, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 89102098 = 1 ∧ iter 125 801918881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89102098 ↔ P 801918881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 3572138. -/
theorem cell5_meet : iter 30 89102098 = iter 30 801918881 := by
  decide +kernel
/-- Cell 6 at j = 2417: u = 99 + 2417*128 = 309475, B = 178257682, arrivals 126/83. -/
theorem cell6_arrivals :
    iter 126 178257682 = 1 ∧ iter 83 1604319137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178257682 ↔ P 1604319137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 178257682 ≠ iter k 1604319137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2417: u = 35 + 2417*256 = 618787, B = 356421394, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 356421394 = 1 ∧ iter 130 3207792545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356421394 ↔ P 3207792545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 53523578. -/
theorem cell7_meet : iter 17 356421394 = iter 17 3207792545 := by
  decide +kernel
/-- Cell 8 at j = 2417: u = 419 + 2417*512 = 1237923, B = 713043730, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 713043730 = 1 ∧ iter 158 6417393569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713043730 ↔ P 6417393569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 60230999. -/
theorem cell8_meet : iter 21 713043730 = iter 21 6417393569 := by
  decide +kernel
/-- Cell 9 at j = 2417: u = 675 + 2417*1024 = 2475683, B = 1425993490, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 1425993490 = 1 ∧ iter 159 12833941409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1425993490 ↔ P 12833941409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 60227030. -/
theorem cell9_meet : iter 22 1425993490 = iter 22 12833941409 := by
  decide +kernel
/-- Cell 10 at j = 2417: u = 163 + 2417*2048 = 4950179, B = 2851303186, arrivals 149/149. -/
theorem cell10_arrivals :
    iter 149 2851303186 = 1 ∧ iter 149 25661728673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2851303186 ↔ P 25661728673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 3055151. -/
theorem cell10_meet : iter 59 2851303186 = iter 59 25661728673 := by
  decide +kernel
/-- Cell 11 at j = 2417: u = 1187 + 2417*4096 = 9901219, B = 5703102226, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5703102226 = 1 ∧ iter 134 51327920033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5703102226 ↔ P 51327920033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 911. -/
theorem cell11_meet : iter 105 5703102226 = iter 105 51327920033 := by
  decide +kernel
/-- Cell 12 at j = 2417: u = 7331 + 2417*8192 = 19807395, B = 11409059602, arrivals 89/200. -/
theorem cell12_arrivals :
    iter 89 11409059602 = 1 ∧ iter 200 102681536417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11409059602 ↔ P 102681536417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11409059602 ≠ iter k 102681536417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2417: u = 3235 + 2417*16384 = 39603363, B = 22811537170, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 22811537170 = 1 ∧ iter 171 205303834529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22811537170 ↔ P 205303834529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 100, value 348806. -/
theorem cell13_meet : iter 100 22811537170 = iter 100 205303834529 := by
  decide +kernel
/-- Cell 14 at j = 2417: u = 11427 + 2417*32768 = 79211683, B = 45625929490, arrivals 191/172. -/
theorem cell14_arrivals :
    iter 191 45625929490 = 1 ∧ iter 172 410633365409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45625929490 ↔ P 410633365409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45625929490 ≠ iter k 410633365409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2417: u = 27811 + 2417*131072 = 316828835, B = 182493409042, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 182493409042 = 1 ∧ iter 166 1642440681377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182493409042 ↔ P 1642440681377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 27127748. -/
theorem cell16_meet : iter 46 182493409042 = iter 46 1642440681377 := by
  decide +kernel
/-- Cell 17 at j = 2417: u = 224419 + 2417*262144 = 633826467, B = 365084045074, arrivals 156/251. -/
theorem cell17_arrivals :
    iter 156 365084045074 = 1 ∧ iter 251 3285756405665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365084045074 ↔ P 3285756405665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 365084045074 ≠ iter k 3285756405665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2417: u = 93347 + 2417*524288 = 1267297443, B = 729963327250, arrivals 214/198. -/
theorem cell18_arrivals :
    iter 214 729963327250 = 1 ∧ iter 198 6569669945249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729963327250 ↔ P 6569669945249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 729963327250 = iter 213 6569669945249 := by
  decide +kernel
/-- Cell 28 at j = 2417: u = 409824419 + 2417*452984832 = 1095274163363, B = 630877918097170, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 630877918097170 = 1 ∧ iter 162 5677901262874529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630877918097170 ↔ P 5677901262874529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 98797411649. -/
theorem cell28_meet : iter 38 630877918097170 = iter 38 5677901262874529 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2417: [1, 3, 4, 6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5569426 ≠ iter k 50124833 ∧
    iter k 22281490 ≠ iter k 200533409 ∧
    iter k 44561170 ≠ iter k 401050529 ∧
    iter k 178257682 ≠ iter k 1604319137 ∧
    iter k 11409059602 ≠ iter k 102681536417 ∧
    iter k 45625929490 ≠ iter k 410633365409 ∧
    iter k 365084045074 ≠ iter k 3285756405665 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2417
