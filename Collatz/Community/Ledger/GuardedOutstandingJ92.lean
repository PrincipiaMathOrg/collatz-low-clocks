set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 92.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 92, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 92 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 92.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ92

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










/-- Cell 0 at j = 92: u = 0 + 92*2 = 184, B = 106066, arrivals 82/69. -/
theorem cell0_arrivals :
    iter 82 106066 = 1 ∧ iter 69 954593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106066 ↔ P 954593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 106066 ≠ iter k 954593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 92: u = 1 + 92*4 = 369, B = 212626, arrivals 56/56. -/
theorem cell1_arrivals :
    iter 56 212626 = 1 ∧ iter 56 1913633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212626 ↔ P 1913633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 119. -/
theorem cell1_meet : iter 33 212626 = iter 33 1913633 := by
  decide +kernel
/-- Cell 2 at j = 92: u = 7 + 92*8 = 743, B = 428050, arrivals 41/84. -/
theorem cell2_arrivals :
    iter 41 428050 = 1 ∧ iter 84 3852449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428050 ↔ P 3852449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 428050 ≠ iter k 3852449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 92: u = 11 + 92*16 = 1483, B = 854290, arrivals 77/161. -/
theorem cell3_arrivals :
    iter 77 854290 = 1 ∧ iter 161 7688609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854290 ↔ P 7688609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 854290 = iter 160 7688609 := by
  decide +kernel
/-- Cell 4 at j = 92: u = 19 + 92*32 = 2963, B = 1706770, arrivals 54/70. -/
theorem cell4_arrivals :
    iter 54 1706770 = 1 ∧ iter 70 15360929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1706770 ↔ P 15360929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 2. -/
theorem cell4_meet : iter 69 1706770 = iter 69 15360929 := by
  decide +kernel
/-- Cell 5 at j = 92: u = 3 + 92*64 = 5891, B = 3393298, arrivals 144/117. -/
theorem cell5_arrivals :
    iter 144 3393298 = 1 ∧ iter 117 30539681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3393298 ↔ P 30539681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3393298 ≠ iter k 30539681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 92: u = 99 + 92*128 = 11875, B = 6840082, arrivals 88/88. -/
theorem cell6_arrivals :
    iter 88 6840082 = 1 ∧ iter 88 61560737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6840082 ↔ P 61560737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 108335. -/
theorem cell6_meet : iter 25 6840082 = iter 25 61560737 := by
  decide +kernel
/-- Cell 7 at j = 92: u = 35 + 92*256 = 23587, B = 13586194, arrivals 62/62. -/
theorem cell7_arrivals :
    iter 62 13586194 = 1 ∧ iter 62 122275745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13586194 ↔ P 122275745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1360154. -/
theorem cell7_meet : iter 16 13586194 = iter 16 122275745 := by
  decide +kernel
/-- Cell 8 at j = 92: u = 419 + 92*512 = 47523, B = 27373330, arrivals 63/63. -/
theorem cell8_arrivals :
    iter 63 27373330 = 1 ∧ iter 63 246359969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27373330 ↔ P 246359969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 81290. -/
theorem cell8_meet : iter 29 27373330 = iter 29 246359969 := by
  decide +kernel
/-- Cell 9 at j = 92: u = 675 + 92*1024 = 94883, B = 54652690, arrivals 129/64. -/
theorem cell9_arrivals :
    iter 129 54652690 = 1 ∧ iter 64 491874209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54652690 ↔ P 491874209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 54652690 ≠ iter k 491874209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 92: u = 163 + 92*2048 = 188579, B = 108621586, arrivals 92/206. -/
theorem cell10_arrivals :
    iter 92 108621586 = 1 ∧ iter 206 977594273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108621586 ↔ P 977594273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 108621586 = iter 205 977594273 := by
  decide +kernel
/-- Cell 11 at j = 92: u = 1187 + 92*4096 = 378019, B = 217739026, arrivals 93/207. -/
theorem cell11_arrivals :
    iter 93 217739026 = 1 ∧ iter 207 1959651233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217739026 ↔ P 1959651233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 217739026 = iter 206 1959651233 := by
  decide +kernel
/-- Cell 12 at j = 92: u = 7331 + 92*8192 = 760995, B = 438333202, arrivals 151/116. -/
theorem cell12_arrivals :
    iter 151 438333202 = 1 ∧ iter 116 3944998817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438333202 ↔ P 3944998817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 438333202 ≠ iter k 3944998817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 92: u = 3235 + 92*16384 = 1510563, B = 870084370, arrivals 133/190. -/
theorem cell13_arrivals :
    iter 133 870084370 = 1 ∧ iter 190 7830759329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870084370 ↔ P 7830759329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 870084370 ≠ iter k 7830759329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 92: u = 11427 + 92*32768 = 3026083, B = 1743023890, arrivals 126/153. -/
theorem cell14_arrivals :
    iter 126 1743023890 = 1 ∧ iter 153 15687215009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1743023890 ↔ P 15687215009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1743023890 ≠ iter k 15687215009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 92: u = 27811 + 92*131072 = 12086435, B = 6961786642, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 6961786642 = 1 ∧ iter 212 62656079777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6961786642 ↔ P 62656079777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 8391944. -/
theorem cell16_meet : iter 62 6961786642 = iter 62 62656079777 := by
  decide +kernel
/-- Cell 17 at j = 92: u = 224419 + 92*262144 = 24341667, B = 14020800274, arrivals 121/121. -/
theorem cell17_arrivals :
    iter 121 14020800274 = 1 ∧ iter 121 126187202465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14020800274 ↔ P 126187202465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 104, value 497. -/
theorem cell17_meet : iter 104 14020800274 = iter 104 126187202465 := by
  decide +kernel
/-- Cell 18 at j = 92: u = 93347 + 92*524288 = 48327843, B = 27836837650, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 27836837650 = 1 ∧ iter 138 250531538849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27836837650 ↔ P 250531538849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 11. -/
theorem cell18_meet : iter 128 27836837650 = iter 128 250531538849 := by
  decide +kernel
/-- Cell 28 at j = 92: u = 409824419 + 92*452984832 = 42084428963, B = 24240631082770, arrivals 257/227. -/
theorem cell28_arrivals :
    iter 257 24240631082770 = 1 ∧ iter 227 218165679744929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24240631082770 ↔ P 218165679744929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 24240631082770 = iter 256 218165679744929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 92: [0, 2, 5, 9, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 106066 ≠ iter k 954593 ∧
    iter k 428050 ≠ iter k 3852449 ∧
    iter k 3393298 ≠ iter k 30539681 ∧
    iter k 54652690 ≠ iter k 491874209 ∧
    iter k 438333202 ≠ iter k 3944998817 ∧
    iter k 870084370 ≠ iter k 7830759329 ∧
    iter k 1743023890 ≠ iter k 15687215009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ92
