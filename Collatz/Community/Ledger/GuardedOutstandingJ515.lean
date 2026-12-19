set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 515.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 515, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 515 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 515.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ515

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










/-- Cell 0 at j = 515: u = 0 + 515*2 = 1030, B = 593362, arrivals 81/70. -/
theorem cell0_arrivals :
    iter 81 593362 = 1 ∧ iter 70 5340257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593362 ↔ P 5340257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 593362 ≠ iter k 5340257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 515: u = 1 + 515*4 = 2061, B = 1187218, arrivals 106/106. -/
theorem cell1_arrivals :
    iter 106 1187218 = 1 ∧ iter 106 10684961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187218 ↔ P 10684961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 22286. -/
theorem cell1_meet : iter 20 1187218 = iter 20 10684961 := by
  decide +kernel
/-- Cell 2 at j = 515: u = 7 + 515*8 = 4127, B = 2377234, arrivals 115/115. -/
theorem cell2_arrivals :
    iter 115 2377234 = 1 ∧ iter 115 21395105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2377234 ↔ P 21395105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 50888. -/
theorem cell2_meet : iter 42 2377234 = iter 42 21395105 := by
  decide +kernel
/-- Cell 3 at j = 515: u = 11 + 515*16 = 8251, B = 4752658, arrivals 192/127. -/
theorem cell3_arrivals :
    iter 192 4752658 = 1 ∧ iter 127 42773921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4752658 ↔ P 42773921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4752658 ≠ iter k 42773921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 515: u = 19 + 515*32 = 16499, B = 9503506, arrivals 71/182. -/
theorem cell4_arrivals :
    iter 71 9503506 = 1 ∧ iter 182 85531553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9503506 ↔ P 85531553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9503506 ≠ iter k 85531553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 515: u = 3 + 515*64 = 32963, B = 18986770, arrivals 86/194. -/
theorem cell5_arrivals :
    iter 86 18986770 = 1 ∧ iter 194 170880929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18986770 ↔ P 170880929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 18986770 = iter 193 170880929 := by
  decide +kernel
/-- Cell 6 at j = 515: u = 99 + 515*128 = 66019, B = 38027026, arrivals 157/87. -/
theorem cell6_arrivals :
    iter 157 38027026 = 1 ∧ iter 87 342243233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38027026 ↔ P 342243233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 38027026 = iter 156 342243233 := by
  decide +kernel
/-- Cell 7 at j = 515: u = 35 + 515*256 = 131875, B = 75960082, arrivals 139/177. -/
theorem cell7_arrivals :
    iter 139 75960082 = 1 ∧ iter 177 683640737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75960082 ↔ P 683640737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 176, value 2. -/
theorem cell7_meet : iter 176 75960082 = iter 176 683640737 := by
  decide +kernel
/-- Cell 8 at j = 515: u = 419 + 515*512 = 264099, B = 152121106, arrivals 105/89. -/
theorem cell8_arrivals :
    iter 105 152121106 = 1 ∧ iter 89 1369089953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152121106 ↔ P 1369089953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 2. -/
theorem cell8_meet : iter 104 152121106 = iter 104 1369089953 := by
  decide +kernel
/-- Cell 9 at j = 515: u = 675 + 515*1024 = 528035, B = 304148242, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 304148242 = 1 ∧ iter 90 2737334177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304148242 ↔ P 2737334177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 128. -/
theorem cell9_meet : iter 83 304148242 = iter 83 2737334177 := by
  decide +kernel
/-- Cell 10 at j = 515: u = 163 + 515*2048 = 1054883, B = 607612690, arrivals 80/80. -/
theorem cell10_arrivals :
    iter 80 607612690 = 1 ∧ iter 80 5468514209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607612690 ↔ P 5468514209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 50807. -/
theorem cell10_meet : iter 50 607612690 = iter 50 5468514209 := by
  decide +kernel
/-- Cell 11 at j = 515: u = 1187 + 515*4096 = 2110627, B = 1215721234, arrivals 124/162. -/
theorem cell11_arrivals :
    iter 124 1215721234 = 1 ∧ iter 162 10941491105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215721234 ↔ P 10941491105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 1215721234 = iter 161 10941491105 := by
  decide +kernel
/-- Cell 12 at j = 515: u = 7331 + 515*8192 = 4226211, B = 2434297618, arrivals 147/147. -/
theorem cell12_arrivals :
    iter 147 2434297618 = 1 ∧ iter 147 21908678561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2434297618 ↔ P 21908678561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 13723865. -/
theorem cell12_meet : iter 36 2434297618 = iter 36 21908678561 := by
  decide +kernel
/-- Cell 13 at j = 515: u = 3235 + 515*16384 = 8440995, B = 4862013202, arrivals 148/229. -/
theorem cell13_arrivals :
    iter 148 4862013202 = 1 ∧ iter 229 43758118817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4862013202 ↔ P 43758118817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4862013202 ≠ iter k 43758118817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 515: u = 11427 + 515*32768 = 16886947, B = 9726881554, arrivals 111/95. -/
theorem cell14_arrivals :
    iter 111 9726881554 = 1 ∧ iter 95 87541933985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9726881554 ↔ P 87541933985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 110, value 2. -/
theorem cell14_meet : iter 110 9726881554 = iter 110 87541933985 := by
  decide +kernel
/-- Cell 16 at j = 515: u = 27811 + 515*131072 = 67529891, B = 38897217298, arrivals 224/97. -/
theorem cell16_arrivals :
    iter 224 38897217298 = 1 ∧ iter 97 350074955681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38897217298 ↔ P 350074955681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 38897217298 ≠ iter k 350074955681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 515: u = 224419 + 515*262144 = 135228579, B = 77891661586, arrivals 130/225. -/
theorem cell17_arrivals :
    iter 130 77891661586 = 1 ∧ iter 225 701024954273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77891661586 ↔ P 701024954273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 77891661586 ≠ iter k 701024954273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 515: u = 93347 + 515*524288 = 270101667, B = 155578560274, arrivals 188/131. -/
theorem cell18_arrivals :
    iter 188 155578560274 = 1 ∧ iter 131 1400207042465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155578560274 ↔ P 1400207042465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 155578560274 ≠ iter k 1400207042465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 515: u = 409824419 + 515*452984832 = 233697012899, B = 134609479429906, arrivals 136/158. -/
theorem cell28_arrivals :
    iter 136 134609479429906 = 1 ∧ iter 158 1211485314869153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134609479429906 ↔ P 1211485314869153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 157, value 2. -/
theorem cell28_meet : iter 157 134609479429906 = iter 157 1211485314869153 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 515: [0, 3, 4, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 593362 ≠ iter k 5340257 ∧
    iter k 4752658 ≠ iter k 42773921 ∧
    iter k 9503506 ≠ iter k 85531553 ∧
    iter k 4862013202 ≠ iter k 43758118817 ∧
    iter k 38897217298 ≠ iter k 350074955681 ∧
    iter k 77891661586 ≠ iter k 701024954273 ∧
    iter k 155578560274 ≠ iter k 1400207042465 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ515
