set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3029.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3029, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3029 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3029.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3029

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










/-- Cell 0 at j = 3029: u = 0 + 3029*2 = 6058, B = 3489490, arrivals 125/209. -/
theorem cell0_arrivals :
    iter 125 3489490 = 1 ∧ iter 209 31405409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3489490 ↔ P 31405409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 208, value 2. -/
theorem cell0_meet : iter 208 3489490 = iter 208 31405409 := by
  decide +kernel
/-- Cell 1 at j = 3029: u = 1 + 3029*4 = 12117, B = 6979474, arrivals 107/72. -/
theorem cell1_arrivals :
    iter 107 6979474 = 1 ∧ iter 72 62815265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6979474 ↔ P 62815265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6979474 ≠ iter k 62815265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3029: u = 7 + 3029*8 = 24239, B = 13961746, arrivals 165/127. -/
theorem cell2_arrivals :
    iter 165 13961746 = 1 ∧ iter 127 125655713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13961746 ↔ P 125655713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13961746 = iter 164 125655713 := by
  decide +kernel
/-- Cell 3 at j = 3029: u = 11 + 3029*16 = 48475, B = 27921682, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27921682 = 1 ∧ iter 109 251295137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27921682 ↔ P 251295137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 995015. -/
theorem cell3_meet : iter 27 27921682 = iter 27 251295137 := by
  decide +kernel
/-- Cell 4 at j = 3029: u = 19 + 3029*32 = 96947, B = 55841554, arrivals 194/194. -/
theorem cell4_arrivals :
    iter 194 55841554 = 1 ∧ iter 194 502573985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55841554 ↔ P 502573985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 746237. -/
theorem cell4_meet : iter 30 55841554 = iter 30 502573985 := by
  decide +kernel
/-- Cell 5 at j = 3029: u = 3 + 3029*64 = 193859, B = 111662866, arrivals 111/190. -/
theorem cell5_arrivals :
    iter 111 111662866 = 1 ∧ iter 190 1004965793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111662866 ↔ P 1004965793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111662866 ≠ iter k 1004965793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3029: u = 99 + 3029*128 = 387811, B = 223379218, arrivals 139/74. -/
theorem cell6_arrivals :
    iter 139 223379218 = 1 ∧ iter 74 2010412961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223379218 ↔ P 2010412961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223379218 ≠ iter k 2010412961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3029: u = 35 + 3029*256 = 775459, B = 446664466, arrivals 292/216. -/
theorem cell7_arrivals :
    iter 292 446664466 = 1 ∧ iter 216 4019980193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446664466 ↔ P 4019980193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 291, value 2. -/
theorem cell7_meet : iter 291 446664466 = iter 291 4019980193 := by
  decide +kernel
/-- Cell 8 at j = 3029: u = 419 + 3029*512 = 1551267, B = 893529874, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 893529874 = 1 ∧ iter 133 8041768865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893529874 ↔ P 8041768865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 1008632. -/
theorem cell8_meet : iter 51 893529874 = iter 51 8041768865 := by
  decide +kernel
/-- Cell 9 at j = 3029: u = 675 + 3029*1024 = 3102371, B = 1786965778, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1786965778 = 1 ∧ iter 142 16082692001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1786965778 ↔ P 16082692001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 37736372. -/
theorem cell9_meet : iter 23 1786965778 = iter 23 16082692001 := by
  decide +kernel
/-- Cell 10 at j = 3029: u = 163 + 3029*2048 = 6203555, B = 3573247762, arrivals 219/173. -/
theorem cell10_arrivals :
    iter 219 3573247762 = 1 ∧ iter 173 32159229857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3573247762 ↔ P 32159229857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3573247762 = iter 218 32159229857 := by
  decide +kernel
/-- Cell 11 at j = 3029: u = 1187 + 3029*4096 = 12407971, B = 7146991378, arrivals 174/82. -/
theorem cell11_arrivals :
    iter 174 7146991378 = 1 ∧ iter 82 64322922401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7146991378 ↔ P 64322922401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 7146991378 = iter 173 64322922401 := by
  decide +kernel
/-- Cell 12 at j = 3029: u = 7331 + 3029*8192 = 24820899, B = 14296837906, arrivals 175/324. -/
theorem cell12_arrivals :
    iter 175 14296837906 = 1 ∧ iter 324 128671541153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14296837906 ↔ P 128671541153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14296837906 ≠ iter k 128671541153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3029: u = 3235 + 3029*16384 = 49630371, B = 28587093778, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 28587093778 = 1 ∧ iter 165 257283844001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28587093778 ↔ P 257283844001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 2587403. -/
theorem cell13_meet : iter 80 28587093778 = iter 80 257283844001 := by
  decide +kernel
/-- Cell 14 at j = 3029: u = 11427 + 3029*32768 = 99265699, B = 57177042706, arrivals 204/139. -/
theorem cell14_arrivals :
    iter 204 57177042706 = 1 ∧ iter 139 514593384353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57177042706 ↔ P 514593384353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57177042706 ≠ iter k 514593384353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3029: u = 27811 + 3029*131072 = 397044899, B = 228697861906, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 228697861906 = 1 ∧ iter 122 2058280757153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228697861906 ↔ P 2058280757153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 104, value 101. -/
theorem cell16_meet : iter 104 228697861906 = iter 104 2058280757153 := by
  decide +kernel
/-- Cell 17 at j = 3029: u = 224419 + 3029*262144 = 794258595, B = 457492950802, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 457492950802 = 1 ∧ iter 180 4117436557217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457492950802 ↔ P 4117436557217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 14591. -/
theorem cell17_meet : iter 120 457492950802 = iter 120 4117436557217 := by
  decide +kernel
/-- Cell 18 at j = 3029: u = 93347 + 3029*524288 = 1588161699, B = 914781138706, arrivals 151/311. -/
theorem cell18_arrivals :
    iter 151 914781138706 = 1 ∧ iter 311 8233030248353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914781138706 ↔ P 8233030248353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 310, value 2. -/
theorem cell18_meet : iter 310 914781138706 = iter 310 8233030248353 := by
  decide +kernel
/-- Cell 28 at j = 3029: u = 409824419 + 3029*452984832 = 1372500880547, B = 790560507195154, arrivals 224/208. -/
theorem cell28_arrivals :
    iter 224 790560507195154 = 1 ∧ iter 208 7115044564756385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790560507195154 ↔ P 7115044564756385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 790560507195154 = iter 223 7115044564756385 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3029: [1, 5, 6, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6979474 ≠ iter k 62815265 ∧
    iter k 111662866 ≠ iter k 1004965793 ∧
    iter k 223379218 ≠ iter k 2010412961 ∧
    iter k 14296837906 ≠ iter k 128671541153 ∧
    iter k 57177042706 ≠ iter k 514593384353 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3029
