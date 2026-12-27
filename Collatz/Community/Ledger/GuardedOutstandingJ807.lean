set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 807.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 807, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 807 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 807.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ807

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










/-- Cell 0 at j = 807: u = 0 + 807*2 = 1614, B = 929746, arrivals 93/131. -/
theorem cell0_arrivals :
    iter 93 929746 = 1 ∧ iter 131 8367713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929746 ↔ P 8367713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 929746 = iter 130 8367713 := by
  decide +kernel
/-- Cell 1 at j = 807: u = 1 + 807*4 = 3229, B = 1859986, arrivals 113/75. -/
theorem cell1_arrivals :
    iter 113 1859986 = 1 ∧ iter 75 16739873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1859986 ↔ P 16739873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1859986 = iter 112 16739873 := by
  decide +kernel
/-- Cell 2 at j = 807: u = 7 + 807*8 = 6463, B = 3722770, arrivals 160/160. -/
theorem cell2_arrivals :
    iter 160 3722770 = 1 ∧ iter 160 33504929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3722770 ↔ P 33504929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 1316. -/
theorem cell2_meet : iter 124 3722770 = iter 124 33504929 := by
  decide +kernel
/-- Cell 3 at j = 807: u = 11 + 807*16 = 12923, B = 7443730, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 7443730 = 1 ∧ iter 96 66993569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7443730 ↔ P 66993569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 38. -/
theorem cell3_meet : iter 81 7443730 = iter 81 66993569 := by
  decide +kernel
/-- Cell 4 at j = 807: u = 19 + 807*32 = 25843, B = 14885650, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 14885650 = 1 ∧ iter 97 133970849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14885650 ↔ P 133970849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 38. -/
theorem cell4_meet : iter 82 14885650 = iter 82 133970849 := by
  decide +kernel
/-- Cell 5 at j = 807: u = 3 + 807*64 = 51651, B = 29751058, arrivals 128/239. -/
theorem cell5_arrivals :
    iter 128 29751058 = 1 ∧ iter 239 267759521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29751058 ↔ P 267759521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29751058 ≠ iter k 267759521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 807: u = 99 + 807*128 = 103395, B = 59555602, arrivals 129/80. -/
theorem cell6_arrivals :
    iter 129 59555602 = 1 ∧ iter 80 536000417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59555602 ↔ P 536000417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59555602 ≠ iter k 536000417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 807: u = 35 + 807*256 = 206627, B = 119017234, arrivals 100/176. -/
theorem cell7_arrivals :
    iter 100 119017234 = 1 ∧ iter 176 1071155105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119017234 ↔ P 1071155105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 119017234 = iter 175 1071155105 := by
  decide +kernel
/-- Cell 8 at j = 807: u = 419 + 807*512 = 413603, B = 238235410, arrivals 101/112. -/
theorem cell8_arrivals :
    iter 101 238235410 = 1 ∧ iter 112 2144118689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238235410 ↔ P 2144118689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 238235410 ≠ iter k 2144118689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 807: u = 675 + 807*1024 = 827043, B = 476376850, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 476376850 = 1 ∧ iter 102 4287391649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476376850 ↔ P 4287391649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 16805. -/
theorem cell9_meet : iter 56 476376850 = iter 56 4287391649 := by
  decide +kernel
/-- Cell 10 at j = 807: u = 163 + 807*2048 = 1652899, B = 952069906, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 952069906 = 1 ∧ iter 103 8568629153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952069906 ↔ P 8568629153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 51, value 119414. -/
theorem cell10_meet : iter 51 952069906 = iter 51 8568629153 := by
  decide +kernel
/-- Cell 11 at j = 807: u = 1187 + 807*4096 = 3306659, B = 1904635666, arrivals 123/188. -/
theorem cell11_arrivals :
    iter 123 1904635666 = 1 ∧ iter 188 17141720993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1904635666 ↔ P 17141720993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1904635666 ≠ iter k 17141720993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 807: u = 7331 + 807*8192 = 6618275, B = 3812126482, arrivals 170/170. -/
theorem cell12_arrivals :
    iter 170 3812126482 = 1 ∧ iter 170 34309138337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3812126482 ↔ P 34309138337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 1316. -/
theorem cell12_meet : iter 134 3812126482 = iter 134 34309138337 := by
  decide +kernel
/-- Cell 13 at j = 807: u = 3235 + 807*16384 = 13225123, B = 7617670930, arrivals 106/106. -/
theorem cell13_arrivals :
    iter 106 7617670930 = 1 ∧ iter 106 68559038369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7617670930 ↔ P 68559038369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 3821753. -/
theorem cell13_meet : iter 49 7617670930 = iter 49 68559038369 := by
  decide +kernel
/-- Cell 14 at j = 807: u = 11427 + 807*32768 = 26455203, B = 15238197010, arrivals 248/121. -/
theorem cell14_arrivals :
    iter 248 15238197010 = 1 ∧ iter 121 137143773089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15238197010 ↔ P 137143773089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15238197010 ≠ iter k 137143773089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 807: u = 27811 + 807*131072 = 105802915, B = 60942479122, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 60942479122 = 1 ∧ iter 185 548482312097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60942479122 ↔ P 548482312097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 90489161. -/
theorem cell16_meet : iter 30 60942479122 = iter 30 548482312097 := by
  decide +kernel
/-- Cell 17 at j = 807: u = 224419 + 807*262144 = 211774627, B = 121982185234, arrivals 213/232. -/
theorem cell17_arrivals :
    iter 213 121982185234 = 1 ∧ iter 232 1097839667105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121982185234 ↔ P 1097839667105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 121982185234 ≠ iter k 1097839667105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 807: u = 93347 + 807*524288 = 423193763, B = 243759607570, arrivals 111/214. -/
theorem cell18_arrivals :
    iter 111 243759607570 = 1 ∧ iter 214 2193836468129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243759607570 ↔ P 2193836468129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 243759607570 ≠ iter k 2193836468129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 807: u = 409824419 + 807*452984832 = 365968583843, B = 210797904293650, arrivals 227/230. -/
theorem cell28_arrivals :
    iter 227 210797904293650 = 1 ∧ iter 230 1897181138642849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210797904293650 ↔ P 1897181138642849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 210797904293650 ≠ iter k 1897181138642849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 807: [5, 6, 8, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29751058 ≠ iter k 267759521 ∧
    iter k 59555602 ≠ iter k 536000417 ∧
    iter k 238235410 ≠ iter k 2144118689 ∧
    iter k 1904635666 ≠ iter k 17141720993 ∧
    iter k 15238197010 ≠ iter k 137143773089 ∧
    iter k 121982185234 ≠ iter k 1097839667105 ∧
    iter k 243759607570 ≠ iter k 2193836468129 ∧
    iter k 210797904293650 ≠ iter k 1897181138642849 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ807
