set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2702.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2702, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2702 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2702.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2702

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










/-- Cell 0 at j = 2702: u = 0 + 2702*2 = 5404, B = 3112786, arrivals 136/120. -/
theorem cell0_arrivals :
    iter 136 3112786 = 1 ∧ iter 120 28015073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3112786 ↔ P 28015073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3112786 = iter 135 28015073 := by
  decide +kernel
/-- Cell 1 at j = 2702: u = 1 + 2702*4 = 10809, B = 6226066, arrivals 129/56. -/
theorem cell1_arrivals :
    iter 129 6226066 = 1 ∧ iter 56 56034593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6226066 ↔ P 56034593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6226066 ≠ iter k 56034593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2702: u = 7 + 2702*8 = 21623, B = 12454930, arrivals 149/84. -/
theorem cell2_arrivals :
    iter 149 12454930 = 1 ∧ iter 84 112094369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12454930 ↔ P 112094369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12454930 ≠ iter k 112094369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2702: u = 11 + 2702*16 = 43243, B = 24908050, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 24908050 = 1 ∧ iter 131 224172449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24908050 ↔ P 224172449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 3125. -/
theorem cell3_meet : iter 51 24908050 = iter 51 224172449 := by
  decide +kernel
/-- Cell 4 at j = 2702: u = 19 + 2702*32 = 86483, B = 49814290, arrivals 159/143. -/
theorem cell4_arrivals :
    iter 159 49814290 = 1 ∧ iter 143 448328609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49814290 ↔ P 448328609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 49814290 = iter 158 448328609 := by
  decide +kernel
/-- Cell 5 at j = 2702: u = 3 + 2702*64 = 172931, B = 99608338, arrivals 133/190. -/
theorem cell5_arrivals :
    iter 133 99608338 = 1 ∧ iter 190 896475041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99608338 ↔ P 896475041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99608338 ≠ iter k 896475041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2702: u = 99 + 2702*128 = 345955, B = 199270162, arrivals 88/110. -/
theorem cell6_arrivals :
    iter 88 199270162 = 1 ∧ iter 110 1793431457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199270162 ↔ P 1793431457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 199270162 = iter 109 1793431457 := by
  decide +kernel
/-- Cell 7 at j = 2702: u = 35 + 2702*256 = 691747, B = 398446354, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 398446354 = 1 ∧ iter 97 3586017185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398446354 ↔ P 3586017185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 8414219. -/
theorem cell7_meet : iter 23 398446354 = iter 23 3586017185 := by
  decide +kernel
/-- Cell 8 at j = 2702: u = 419 + 2702*512 = 1383843, B = 797093650, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 797093650 = 1 ∧ iter 112 7173842849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797093650 ↔ P 7173842849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 89774291. -/
theorem cell8_meet : iter 19 797093650 = iter 19 7173842849 := by
  decide +kernel
/-- Cell 9 at j = 2702: u = 675 + 2702*1024 = 2767523, B = 1594093330, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1594093330 = 1 ∧ iter 113 14346839969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1594093330 ↔ P 14346839969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 17974073. -/
theorem cell9_meet : iter 35 1594093330 = iter 35 14346839969 := by
  decide +kernel
/-- Cell 10 at j = 2702: u = 163 + 2702*2048 = 5533859, B = 3187502866, arrivals 176/130. -/
theorem cell10_arrivals :
    iter 176 3187502866 = 1 ∧ iter 130 28687525793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3187502866 ↔ P 28687525793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3187502866 = iter 175 28687525793 := by
  decide +kernel
/-- Cell 11 at j = 2702: u = 1187 + 2702*4096 = 11068579, B = 6375501586, arrivals 101/166. -/
theorem cell11_arrivals :
    iter 101 6375501586 = 1 ∧ iter 166 57379514273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6375501586 ↔ P 57379514273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6375501586 ≠ iter k 57379514273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2702: u = 7331 + 2702*8192 = 22142115, B = 12753858322, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 12753858322 = 1 ∧ iter 159 114784724897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12753858322 ↔ P 114784724897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 44435. -/
theorem cell12_meet : iter 53 12753858322 = iter 53 114784724897 := by
  decide +kernel
/-- Cell 13 at j = 2702: u = 3235 + 2702*16384 = 44272803, B = 25501134610, arrivals 103/198. -/
theorem cell13_arrivals :
    iter 103 25501134610 = 1 ∧ iter 198 229510211489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25501134610 ↔ P 229510211489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25501134610 ≠ iter k 229510211489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2702: u = 11427 + 2702*32768 = 88550563, B = 51005124370, arrivals 218/123. -/
theorem cell14_arrivals :
    iter 218 51005124370 = 1 ∧ iter 123 459046119329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51005124370 ↔ P 459046119329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51005124370 ≠ iter k 459046119329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2702: u = 27811 + 2702*131072 = 354184355, B = 204010188562, arrivals 152/136. -/
theorem cell16_arrivals :
    iter 152 204010188562 = 1 ∧ iter 136 1836091697057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204010188562 ↔ P 1836091697057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 2. -/
theorem cell16_meet : iter 151 204010188562 = iter 151 1836091697057 := by
  decide +kernel
/-- Cell 17 at j = 2702: u = 224419 + 2702*262144 = 708537507, B = 408117604114, arrivals 99/191. -/
theorem cell17_arrivals :
    iter 99 408117604114 = 1 ∧ iter 191 3673058437025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408117604114 ↔ P 3673058437025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 408117604114 = iter 190 3673058437025 := by
  decide +kernel
/-- Cell 18 at j = 2702: u = 93347 + 2702*524288 = 1416719523, B = 816030445330, arrivals 173/184. -/
theorem cell18_arrivals :
    iter 173 816030445330 = 1 ∧ iter 184 7344274007969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816030445330 ↔ P 7344274007969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 816030445330 ≠ iter k 7344274007969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2702: u = 409824419 + 2702*452984832 = 1224374840483, B = 705239908118290, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 705239908118290 = 1 ∧ iter 227 6347159173064609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705239908118290 ↔ P 6347159173064609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 133, value 2001476. -/
theorem cell28_meet : iter 133 705239908118290 = iter 133 6347159173064609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2702: [1, 2, 5, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6226066 ≠ iter k 56034593 ∧
    iter k 12454930 ≠ iter k 112094369 ∧
    iter k 99608338 ≠ iter k 896475041 ∧
    iter k 6375501586 ≠ iter k 57379514273 ∧
    iter k 25501134610 ≠ iter k 229510211489 ∧
    iter k 51005124370 ≠ iter k 459046119329 ∧
    iter k 816030445330 ≠ iter k 7344274007969 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2702
