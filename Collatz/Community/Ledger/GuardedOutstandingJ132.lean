set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 132.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 132, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 132 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 132.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ132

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










/-- Cell 0 at j = 132: u = 0 + 132*2 = 264, B = 152146, arrivals 111/57. -/
theorem cell0_arrivals :
    iter 111 152146 = 1 ∧ iter 57 1369313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152146 ↔ P 1369313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 152146 = iter 110 1369313 := by
  decide +kernel
/-- Cell 1 at j = 132: u = 1 + 132*4 = 529, B = 304786, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 304786 = 1 ∧ iter 93 2743073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304786 ↔ P 2743073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 304786 = iter 130 2743073 := by
  decide +kernel
/-- Cell 2 at j = 132: u = 7 + 132*8 = 1063, B = 612370, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 612370 = 1 ∧ iter 151 5511329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612370 ↔ P 5511329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 65, value 2492. -/
theorem cell2_meet : iter 65 612370 = iter 65 5511329 := by
  decide +kernel
/-- Cell 3 at j = 132: u = 11 + 132*16 = 2123, B = 1222930, arrivals 114/171. -/
theorem cell3_arrivals :
    iter 114 1222930 = 1 ∧ iter 171 11006369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222930 ↔ P 11006369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1222930 ≠ iter k 11006369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 132: u = 19 + 132*32 = 4243, B = 2444050, arrivals 107/153. -/
theorem cell4_arrivals :
    iter 107 2444050 = 1 ∧ iter 153 21996449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2444050 ↔ P 21996449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 2444050 = iter 152 21996449 := by
  decide +kernel
/-- Cell 5 at j = 132: u = 3 + 132*64 = 8451, B = 4867858, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 4867858 = 1 ∧ iter 116 43810721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4867858 ↔ P 43810721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 4178. -/
theorem cell5_meet : iter 72 4867858 = iter 72 43810721 := by
  decide +kernel
/-- Cell 6 at j = 132: u = 99 + 132*128 = 16995, B = 9789202, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 9789202 = 1 ∧ iter 136 88102817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9789202 ↔ P 88102817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 36794. -/
theorem cell6_meet : iter 35 9789202 = iter 35 88102817 := by
  decide +kernel
/-- Cell 7 at j = 132: u = 35 + 132*256 = 33827, B = 19484434, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 19484434 = 1 ∧ iter 137 175359905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19484434 ↔ P 175359905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1950644. -/
theorem cell7_meet : iter 16 19484434 = iter 16 175359905 := by
  decide +kernel
/-- Cell 8 at j = 132: u = 419 + 132*512 = 68003, B = 39169810, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 39169810 = 1 ∧ iter 119 352528289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39169810 ↔ P 352528289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 38. -/
theorem cell8_meet : iter 104 39169810 = iter 104 352528289 := by
  decide +kernel
/-- Cell 9 at j = 132: u = 675 + 132*1024 = 135843, B = 78245650, arrivals 131/158. -/
theorem cell9_arrivals :
    iter 131 78245650 = 1 ∧ iter 158 704210849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78245650 ↔ P 704210849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 78245650 ≠ iter k 704210849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 132: u = 163 + 132*2048 = 270499, B = 155807506, arrivals 121/159. -/
theorem cell10_arrivals :
    iter 121 155807506 = 1 ∧ iter 159 1402267553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155807506 ↔ P 1402267553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 155807506 = iter 158 1402267553 := by
  decide +kernel
/-- Cell 11 at j = 132: u = 1187 + 132*4096 = 541859, B = 312110866, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 312110866 = 1 ∧ iter 141 2808997793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312110866 ↔ P 2808997793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 25025294. -/
theorem cell11_meet : iter 29 312110866 = iter 29 2808997793 := by
  decide +kernel
/-- Cell 12 at j = 132: u = 7331 + 132*8192 = 1088675, B = 627076882, arrivals 142/264. -/
theorem cell12_arrivals :
    iter 142 627076882 = 1 ∧ iter 264 5643691937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627076882 ↔ P 5643691937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 627076882 = iter 263 5643691937 := by
  decide +kernel
/-- Cell 13 at j = 132: u = 3235 + 132*16384 = 2165923, B = 1247571730, arrivals 154/181. -/
theorem cell13_arrivals :
    iter 154 1247571730 = 1 ∧ iter 181 11228145569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247571730 ↔ P 11228145569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1247571730 ≠ iter k 11228145569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 132: u = 11427 + 132*32768 = 4336803, B = 2497998610, arrivals 106/109. -/
theorem cell14_arrivals :
    iter 106 2497998610 = 1 ∧ iter 109 22481987489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2497998610 ↔ P 22481987489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2497998610 ≠ iter k 22481987489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 132: u = 27811 + 132*131072 = 17329315, B = 9981685522, arrivals 111/89. -/
theorem cell16_arrivals :
    iter 111 9981685522 = 1 ∧ iter 89 89835169697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9981685522 ↔ P 89835169697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 2. -/
theorem cell16_meet : iter 110 9981685522 = iter 110 89835169697 := by
  decide +kernel
/-- Cell 17 at j = 132: u = 224419 + 132*262144 = 34827427, B = 20060598034, arrivals 128/193. -/
theorem cell17_arrivals :
    iter 128 20060598034 = 1 ∧ iter 193 180545382305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20060598034 ↔ P 180545382305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 20060598034 ≠ iter k 180545382305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 132: u = 93347 + 132*524288 = 69299363, B = 39916433170, arrivals 186/140. -/
theorem cell18_arrivals :
    iter 186 39916433170 = 1 ∧ iter 140 359247898529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39916433170 ↔ P 359247898529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 39916433170 = iter 185 359247898529 := by
  decide +kernel
/-- Cell 28 at j = 132: u = 409824419 + 132*452984832 = 60203822243, B = 34677401612050, arrivals 210/237. -/
theorem cell28_arrivals :
    iter 210 34677401612050 = 1 ∧ iter 237 312096614508449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34677401612050 ↔ P 312096614508449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 34677401612050 ≠ iter k 312096614508449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 132: [3, 9, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1222930 ≠ iter k 11006369 ∧
    iter k 78245650 ≠ iter k 704210849 ∧
    iter k 1247571730 ≠ iter k 11228145569 ∧
    iter k 2497998610 ≠ iter k 22481987489 ∧
    iter k 20060598034 ≠ iter k 180545382305 ∧
    iter k 34677401612050 ≠ iter k 312096614508449 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ132
