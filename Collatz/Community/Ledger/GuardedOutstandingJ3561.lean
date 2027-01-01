set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3561.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3561, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3561 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3561.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3561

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










/-- Cell 0 at j = 3561: u = 0 + 3561*2 = 7122, B = 4102354, arrivals 111/122. -/
theorem cell0_arrivals :
    iter 111 4102354 = 1 ∧ iter 122 36921185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4102354 ↔ P 36921185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4102354 ≠ iter k 36921185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3561: u = 1 + 3561*4 = 14245, B = 8205202, arrivals 131/123. -/
theorem cell1_arrivals :
    iter 131 8205202 = 1 ∧ iter 123 73846817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8205202 ↔ P 73846817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8205202 = iter 130 73846817 := by
  decide +kernel
/-- Cell 2 at j = 3561: u = 7 + 3561*8 = 28495, B = 16413202, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 16413202 = 1 ∧ iter 113 147718817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16413202 ↔ P 147718817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 333497. -/
theorem cell2_meet : iter 50 16413202 = iter 50 147718817 := by
  decide +kernel
/-- Cell 3 at j = 3561: u = 11 + 3561*16 = 56987, B = 32824594, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 32824594 = 1 ∧ iter 114 295421345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32824594 ↔ P 295421345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 5263805. -/
theorem cell3_meet : iter 28 32824594 = iter 28 295421345 := by
  decide +kernel
/-- Cell 4 at j = 3561: u = 19 + 3561*32 = 113971, B = 65647378, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 65647378 = 1 ∧ iter 126 590826401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65647378 ↔ P 590826401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 185051. -/
theorem cell4_meet : iter 37 65647378 = iter 37 590826401 := by
  decide +kernel
/-- Cell 5 at j = 3561: u = 3 + 3561*64 = 227907, B = 131274514, arrivals 192/192. -/
theorem cell5_arrivals :
    iter 192 131274514 = 1 ∧ iter 192 1181470625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131274514 ↔ P 1181470625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 42102767. -/
theorem cell5_meet : iter 27 131274514 = iter 27 1181470625 := by
  decide +kernel
/-- Cell 6 at j = 3561: u = 99 + 3561*128 = 455907, B = 262602514, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 262602514 = 1 ∧ iter 117 2363422625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262602514 ↔ P 2363422625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 99819479. -/
theorem cell6_meet : iter 22 262602514 = iter 22 2363422625 := by
  decide +kernel
/-- Cell 7 at j = 3561: u = 35 + 3561*256 = 911651, B = 525111058, arrivals 305/305. -/
theorem cell7_arrivals :
    iter 305 525111058 = 1 ∧ iter 305 4725999521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525111058 ↔ P 4725999521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 78855599. -/
theorem cell7_meet : iter 17 525111058 = iter 17 4725999521 := by
  decide +kernel
/-- Cell 8 at j = 3561: u = 419 + 3561*512 = 1823651, B = 1050423058, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1050423058 = 1 ∧ iter 119 9453807521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050423058 ↔ P 9453807521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 59153015. -/
theorem cell8_meet : iter 20 1050423058 = iter 20 9453807521 := by
  decide +kernel
/-- Cell 9 at j = 3561: u = 675 + 3561*1024 = 3647139, B = 2100752146, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2100752146 = 1 ∧ iter 120 18906769313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2100752146 ↔ P 18906769313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 59150369. -/
theorem cell9_meet : iter 21 2100752146 = iter 21 18906769313 := by
  decide +kernel
/-- Cell 10 at j = 3561: u = 163 + 3561*2048 = 7293091, B = 4200820498, arrivals 121/197. -/
theorem cell10_arrivals :
    iter 121 4200820498 = 1 ∧ iter 197 37807384481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4200820498 ↔ P 37807384481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4200820498 = iter 196 37807384481 := by
  decide +kernel
/-- Cell 11 at j = 3561: u = 1187 + 3561*4096 = 14587043, B = 8402136850, arrivals 133/141. -/
theorem cell11_arrivals :
    iter 133 8402136850 = 1 ∧ iter 141 75619231649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8402136850 ↔ P 75619231649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8402136850 = iter 140 75619231649 := by
  decide +kernel
/-- Cell 12 at j = 3561: u = 7331 + 3561*8192 = 29179043, B = 16807128850, arrivals 199/153. -/
theorem cell12_arrivals :
    iter 199 16807128850 = 1 ∧ iter 153 151264159649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16807128850 ↔ P 151264159649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16807128850 = iter 198 151264159649 := by
  decide +kernel
/-- Cell 13 at j = 3561: u = 3235 + 3561*16384 = 58346659, B = 33607675666, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 33607675666 = 1 ∧ iter 138 302469080993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33607675666 ↔ P 302469080993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 252627113. -/
theorem cell13_meet : iter 34 33607675666 = iter 34 302469080993 := by
  decide +kernel
/-- Cell 14 at j = 3561: u = 11427 + 3561*32768 = 116698275, B = 67218206482, arrivals 155/174. -/
theorem cell14_arrivals :
    iter 155 67218206482 = 1 ∧ iter 174 604963858337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67218206482 ↔ P 604963858337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67218206482 ≠ iter k 604963858337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3561: u = 27811 + 3561*131072 = 466775203, B = 268862517010, arrivals 141/146. -/
theorem cell16_arrivals :
    iter 141 268862517010 = 1 ∧ iter 146 2419762653089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268862517010 ↔ P 2419762653089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 268862517010 ≠ iter k 2419762653089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3561: u = 224419 + 3561*262144 = 933719203, B = 537822261010, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 537822261010 = 1 ∧ iter 158 4840400349089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537822261010 ↔ P 4840400349089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 23688173. -/
theorem cell17_meet : iter 43 537822261010 = iter 43 4840400349089 := by
  decide +kernel
/-- Cell 18 at j = 3561: u = 93347 + 3561*524288 = 1867082915, B = 1075439759122, arrivals 140/400. -/
theorem cell18_arrivals :
    iter 140 1075439759122 = 1 ∧ iter 400 9678957832097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075439759122 ↔ P 9678957832097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 399, value 2. -/
theorem cell18_meet : iter 399 1075439759122 = iter 399 9678957832097 := by
  decide +kernel
/-- Cell 28 at j = 3561: u = 409824419 + 3561*452984832 = 1613488811171, B = 929369555234578, arrivals 202/210. -/
theorem cell28_arrivals :
    iter 202 929369555234578 = 1 ∧ iter 210 8364325997111201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929369555234578 ↔ P 8364325997111201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 929369555234578 = iter 209 8364325997111201 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3561: [0, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4102354 ≠ iter k 36921185 ∧
    iter k 67218206482 ≠ iter k 604963858337 ∧
    iter k 268862517010 ≠ iter k 2419762653089 :=
  ⟨cell0_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3561
