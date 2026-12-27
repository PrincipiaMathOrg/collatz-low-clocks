set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 827.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 827, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 827 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 827.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ827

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










/-- Cell 0 at j = 827: u = 0 + 827*2 = 1654, B = 952786, arrivals 82/120. -/
theorem cell0_arrivals :
    iter 82 952786 = 1 ∧ iter 120 8575073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952786 ↔ P 8575073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 952786 = iter 119 8575073 := by
  decide +kernel
/-- Cell 1 at j = 827: u = 1 + 827*4 = 3309, B = 1906066, arrivals 56/197. -/
theorem cell1_arrivals :
    iter 56 1906066 = 1 ∧ iter 197 17154593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1906066 ↔ P 17154593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1906066 ≠ iter k 17154593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 827: u = 7 + 827*8 = 6623, B = 3814930, arrivals 87/122. -/
theorem cell2_arrivals :
    iter 87 3814930 = 1 ∧ iter 122 34334369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3814930 ↔ P 34334369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3814930 ≠ iter k 34334369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 827: u = 11 + 827*16 = 13243, B = 7628050, arrivals 161/104. -/
theorem cell3_arrivals :
    iter 161 7628050 = 1 ∧ iter 104 68652449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7628050 ↔ P 68652449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7628050 ≠ iter k 68652449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 827: u = 19 + 827*32 = 26483, B = 15254290, arrivals 59/124. -/
theorem cell4_arrivals :
    iter 59 15254290 = 1 ∧ iter 124 137288609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15254290 ↔ P 137288609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15254290 ≠ iter k 137288609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 827: u = 3 + 827*64 = 52931, B = 30488338, arrivals 90/247. -/
theorem cell5_arrivals :
    iter 90 30488338 = 1 ∧ iter 247 274395041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30488338 ↔ P 274395041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30488338 ≠ iter k 274395041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 827: u = 99 + 827*128 = 105955, B = 61030162, arrivals 126/107. -/
theorem cell6_arrivals :
    iter 126 61030162 = 1 ∧ iter 107 549271457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61030162 ↔ P 549271457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 61030162 ≠ iter k 549271457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 827: u = 35 + 827*256 = 211747, B = 121966354, arrivals 165/127. -/
theorem cell7_arrivals :
    iter 165 121966354 = 1 ∧ iter 127 1097697185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121966354 ↔ P 1097697185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 121966354 = iter 164 1097697185 := by
  decide +kernel
/-- Cell 8 at j = 827: u = 419 + 827*512 = 423843, B = 244133650, arrivals 109/128. -/
theorem cell8_arrivals :
    iter 109 244133650 = 1 ∧ iter 128 2197202849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244133650 ↔ P 2197202849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 244133650 ≠ iter k 2197202849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 827: u = 675 + 827*1024 = 847523, B = 488173330, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 488173330 = 1 ∧ iter 167 4393559969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488173330 ↔ P 4393559969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 10898. -/
theorem cell9_meet : iter 63 488173330 = iter 63 4393559969 := by
  decide +kernel
/-- Cell 10 at j = 827: u = 163 + 827*2048 = 1693859, B = 975662866, arrivals 84/149. -/
theorem cell10_arrivals :
    iter 84 975662866 = 1 ∧ iter 149 8780965793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975662866 ↔ P 8780965793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 975662866 ≠ iter k 8780965793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 827: u = 1187 + 827*4096 = 3388579, B = 1951821586, arrivals 188/207. -/
theorem cell11_arrivals :
    iter 188 1951821586 = 1 ∧ iter 207 17566394273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1951821586 ↔ P 17566394273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1951821586 ≠ iter k 17566394273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 827: u = 7331 + 827*8192 = 6782115, B = 3906498322, arrivals 97/113. -/
theorem cell12_arrivals :
    iter 97 3906498322 = 1 ∧ iter 113 35158484897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3906498322 ↔ P 35158484897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 112, value 2. -/
theorem cell12_meet : iter 112 3906498322 = iter 112 35158484897 := by
  decide +kernel
/-- Cell 13 at j = 827: u = 3235 + 827*16384 = 13552803, B = 7806414610, arrivals 190/190. -/
theorem cell13_arrivals :
    iter 190 7806414610 = 1 ∧ iter 190 70257731489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7806414610 ↔ P 70257731489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 14307698. -/
theorem cell13_meet : iter 82 7806414610 = iter 82 70257731489 := by
  decide +kernel
/-- Cell 14 at j = 827: u = 11427 + 827*32768 = 27110563, B = 15615684370, arrivals 153/172. -/
theorem cell14_arrivals :
    iter 153 15615684370 = 1 ∧ iter 172 140541159329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15615684370 ↔ P 140541159329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15615684370 ≠ iter k 140541159329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 827: u = 27811 + 827*131072 = 108424355, B = 62452428562, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 62452428562 = 1 ∧ iter 109 562071857057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62452428562 ↔ P 562071857057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 123641570. -/
theorem cell16_meet : iter 28 62452428562 = iter 28 562071857057 := by
  decide +kernel
/-- Cell 17 at j = 827: u = 224419 + 827*262144 = 217017507, B = 125002084114, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 125002084114 = 1 ∧ iter 159 1125018757025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125002084114 ↔ P 1125018757025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 70552127. -/
theorem cell17_meet : iter 52 125002084114 = iter 52 1125018757025 := by
  decide +kernel
/-- Cell 18 at j = 827: u = 93347 + 827*524288 = 433679523, B = 249799405330, arrivals 119/119. -/
theorem cell18_arrivals :
    iter 119 249799405330 = 1 ∧ iter 119 2248194647969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249799405330 ↔ P 2248194647969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 173. -/
theorem cell18_meet : iter 97 249799405330 = iter 97 2248194647969 := by
  decide +kernel
/-- Cell 28 at j = 827: u = 409824419 + 827*452984832 = 375028280483, B = 216016289558290, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 216016289558290 = 1 ∧ iter 227 1944146606024609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216016289558290 ↔ P 1944146606024609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 11. -/
theorem cell28_meet : iter 217 216016289558290 = iter 217 1944146606024609 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 827: [1, 2, 3, 4, 5, 6, 8, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1906066 ≠ iter k 17154593 ∧
    iter k 3814930 ≠ iter k 34334369 ∧
    iter k 7628050 ≠ iter k 68652449 ∧
    iter k 15254290 ≠ iter k 137288609 ∧
    iter k 30488338 ≠ iter k 274395041 ∧
    iter k 61030162 ≠ iter k 549271457 ∧
    iter k 244133650 ≠ iter k 2197202849 ∧
    iter k 975662866 ≠ iter k 8780965793 ∧
    iter k 1951821586 ≠ iter k 17566394273 ∧
    iter k 15615684370 ≠ iter k 140541159329 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ827
