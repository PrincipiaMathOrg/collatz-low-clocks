set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 575.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 575, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 575 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 575.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ575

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










/-- Cell 0 at j = 575: u = 0 + 575*2 = 1150, B = 662482, arrivals 83/83. -/
theorem cell0_arrivals :
    iter 83 662482 = 1 ∧ iter 83 5962337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662482 ↔ P 5962337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 226901. -/
theorem cell0_meet : iter 38 662482 = iter 38 5962337 := by
  decide +kernel
/-- Cell 1 at j = 575: u = 1 + 575*4 = 2301, B = 1325458, arrivals 111/84. -/
theorem cell1_arrivals :
    iter 111 1325458 = 1 ∧ iter 84 11929121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1325458 ↔ P 11929121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1325458 ≠ iter k 11929121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 575: u = 7 + 575*8 = 4607, B = 2653714, arrivals 123/85. -/
theorem cell2_arrivals :
    iter 123 2653714 = 1 ∧ iter 85 23883425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2653714 ↔ P 23883425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 2653714 = iter 122 23883425 := by
  decide +kernel
/-- Cell 3 at j = 575: u = 11 + 575*16 = 9211, B = 5305618, arrivals 51/113. -/
theorem cell3_arrivals :
    iter 51 5305618 = 1 ∧ iter 113 47750561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5305618 ↔ P 47750561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 112, value 2. -/
theorem cell3_meet : iter 112 5305618 = iter 112 47750561 := by
  decide +kernel
/-- Cell 4 at j = 575: u = 19 + 575*32 = 18419, B = 10609426, arrivals 190/87. -/
theorem cell4_arrivals :
    iter 190 10609426 = 1 ∧ iter 87 95484833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10609426 ↔ P 95484833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10609426 ≠ iter k 95484833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 575: u = 3 + 575*64 = 36803, B = 21198610, arrivals 88/153. -/
theorem cell5_arrivals :
    iter 88 21198610 = 1 ∧ iter 153 190787489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21198610 ↔ P 190787489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21198610 ≠ iter k 190787489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 575: u = 99 + 575*128 = 73699, B = 42450706, arrivals 146/54. -/
theorem cell6_arrivals :
    iter 146 42450706 = 1 ∧ iter 54 382056353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42450706 ↔ P 382056353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 42450706 = iter 145 382056353 := by
  decide +kernel
/-- Cell 7 at j = 575: u = 35 + 575*256 = 147235, B = 84807442, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 84807442 = 1 ∧ iter 155 763266977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84807442 ↔ P 763266977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 19103222. -/
theorem cell7_meet : iter 18 84807442 = iter 18 763266977 := by
  decide +kernel
/-- Cell 8 at j = 575: u = 419 + 575*512 = 294819, B = 169815826, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 169815826 = 1 ∧ iter 110 1528342433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169815826 ↔ P 1528342433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 73, value 72866. -/
theorem cell8_meet : iter 73 169815826 = iter 73 1528342433 := by
  decide +kernel
/-- Cell 9 at j = 575: u = 675 + 575*1024 = 589475, B = 339537682, arrivals 176/149. -/
theorem cell9_arrivals :
    iter 176 339537682 = 1 ∧ iter 149 3055839137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339537682 ↔ P 3055839137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 339537682 ≠ iter k 3055839137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 575: u = 163 + 575*2048 = 1177763, B = 678391570, arrivals 196/196. -/
theorem cell10_arrivals :
    iter 196 678391570 = 1 ∧ iter 196 6105524129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678391570 ↔ P 6105524129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 77, value 163736. -/
theorem cell10_meet : iter 77 678391570 = iter 77 6105524129 := by
  decide +kernel
/-- Cell 11 at j = 575: u = 1187 + 575*4096 = 2356387, B = 1357278994, arrivals 94/159. -/
theorem cell11_arrivals :
    iter 94 1357278994 = 1 ∧ iter 159 12215510945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1357278994 ↔ P 12215510945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1357278994 ≠ iter k 12215510945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 575: u = 7331 + 575*8192 = 4717731, B = 2717413138, arrivals 122/122. -/
theorem cell12_arrivals :
    iter 122 2717413138 = 1 ∧ iter 122 24456718241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2717413138 ↔ P 24456718241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 99, value 344. -/
theorem cell12_meet : iter 99 2717413138 = iter 99 24456718241 := by
  decide +kernel
/-- Cell 13 at j = 575: u = 3235 + 575*16384 = 9424035, B = 5428244242, arrivals 199/126. -/
theorem cell13_arrivals :
    iter 199 5428244242 = 1 ∧ iter 126 48854198177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5428244242 ↔ P 48854198177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5428244242 ≠ iter k 48854198177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 575: u = 11427 + 575*32768 = 18853027, B = 10859343634, arrivals 162/238. -/
theorem cell14_arrivals :
    iter 162 10859343634 = 1 ∧ iter 238 97734092705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10859343634 ↔ P 97734092705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 10859343634 = iter 237 97734092705 := by
  decide +kernel
/-- Cell 16 at j = 575: u = 27811 + 575*131072 = 75394211, B = 43427065618, arrivals 99/126. -/
theorem cell16_arrivals :
    iter 99 43427065618 = 1 ∧ iter 126 390843590561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43427065618 ↔ P 390843590561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 43427065618 ≠ iter k 390843590561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 575: u = 224419 + 575*262144 = 150957219, B = 86951358226, arrivals 306/165. -/
theorem cell17_arrivals :
    iter 306 86951358226 = 1 ∧ iter 165 782562224033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86951358226 ↔ P 782562224033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 86951358226 ≠ iter k 782562224033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 575: u = 93347 + 575*524288 = 301558947, B = 173697953554, arrivals 212/166. -/
theorem cell18_arrivals :
    iter 212 173697953554 = 1 ∧ iter 166 1563281581985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173697953554 ↔ P 1563281581985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 173697953554 = iter 211 1563281581985 := by
  decide +kernel
/-- Cell 28 at j = 575: u = 409824419 + 575*452984832 = 260876102819, B = 150264635223826, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 150264635223826 = 1 ∧ iter 163 1352381717014433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150264635223826 ↔ P 1352381717014433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 136, value 5924. -/
theorem cell28_meet : iter 136 150264635223826 = iter 136 1352381717014433 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 575: [1, 4, 5, 9, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1325458 ≠ iter k 11929121 ∧
    iter k 10609426 ≠ iter k 95484833 ∧
    iter k 21198610 ≠ iter k 190787489 ∧
    iter k 339537682 ≠ iter k 3055839137 ∧
    iter k 1357278994 ≠ iter k 12215510945 ∧
    iter k 5428244242 ≠ iter k 48854198177 ∧
    iter k 43427065618 ≠ iter k 390843590561 ∧
    iter k 86951358226 ≠ iter k 782562224033 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ575
