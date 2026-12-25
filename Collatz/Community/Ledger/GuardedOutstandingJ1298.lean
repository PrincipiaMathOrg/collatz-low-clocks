set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1298.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1298, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1298 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1298.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1298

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










/-- Cell 0 at j = 1298: u = 0 + 1298*2 = 2596, B = 1495378, arrivals 160/146. -/
theorem cell0_arrivals :
    iter 160 1495378 = 1 ∧ iter 146 13458401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1495378 ↔ P 13458401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 1495378 = iter 159 13458401 := by
  decide +kernel
/-- Cell 1 at j = 1298: u = 1 + 1298*4 = 5193, B = 2991250, arrivals 93/161. -/
theorem cell1_arrivals :
    iter 93 2991250 = 1 ∧ iter 161 26921249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2991250 ↔ P 26921249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 2991250 = iter 160 26921249 := by
  decide +kernel
/-- Cell 2 at j = 1298: u = 7 + 1298*8 = 10391, B = 5985298, arrivals 56/167. -/
theorem cell2_arrivals :
    iter 56 5985298 = 1 ∧ iter 167 53867681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5985298 ↔ P 53867681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5985298 ≠ iter k 53867681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1298: u = 11 + 1298*16 = 20779, B = 11968786, arrivals 206/179. -/
theorem cell3_arrivals :
    iter 206 11968786 = 1 ∧ iter 179 107719073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11968786 ↔ P 107719073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11968786 ≠ iter k 107719073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1298: u = 19 + 1298*32 = 41555, B = 23935762, arrivals 58/115. -/
theorem cell4_arrivals :
    iter 58 23935762 = 1 ∧ iter 115 215421857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23935762 ↔ P 215421857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23935762 ≠ iter k 215421857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1298: u = 3 + 1298*64 = 83075, B = 47851282, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 47851282 = 1 ∧ iter 170 430661537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47851282 ↔ P 430661537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 109505. -/
theorem cell5_meet : iter 69 47851282 = iter 69 430661537 := by
  decide +kernel
/-- Cell 6 at j = 1298: u = 99 + 1298*128 = 166243, B = 95756050, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 95756050 = 1 ∧ iter 98 861804449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95756050 ↔ P 861804449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 768647. -/
theorem cell6_meet : iter 45 95756050 = iter 45 861804449 := by
  decide +kernel
/-- Cell 7 at j = 1298: u = 35 + 1298*256 = 332323, B = 191418130, arrivals 83/167. -/
theorem cell7_arrivals :
    iter 83 191418130 = 1 ∧ iter 167 1722763169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191418130 ↔ P 1722763169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 191418130 = iter 166 1722763169 := by
  decide +kernel
/-- Cell 8 at j = 1298: u = 419 + 1298*512 = 664995, B = 383037202, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 383037202 = 1 ∧ iter 165 3447334817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383037202 ↔ P 3447334817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 64710515. -/
theorem cell8_meet : iter 20 383037202 = iter 20 3447334817 := by
  decide +kernel
/-- Cell 9 at j = 1298: u = 675 + 1298*1024 = 1329827, B = 765980434, arrivals 85/101. -/
theorem cell9_arrivals :
    iter 85 765980434 = 1 ∧ iter 101 6893823905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765980434 ↔ P 6893823905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2. -/
theorem cell9_meet : iter 100 765980434 = iter 100 6893823905 := by
  decide +kernel
/-- Cell 10 at j = 1298: u = 163 + 1298*2048 = 2658467, B = 1531277074, arrivals 110/170. -/
theorem cell10_arrivals :
    iter 110 1531277074 = 1 ∧ iter 170 13781493665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1531277074 ↔ P 13781493665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1531277074 = iter 169 13781493665 := by
  decide +kernel
/-- Cell 11 at j = 1298: u = 1187 + 1298*4096 = 5317795, B = 3063050002, arrivals 171/176. -/
theorem cell11_arrivals :
    iter 171 3063050002 = 1 ∧ iter 176 27567450017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3063050002 ↔ P 27567450017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3063050002 ≠ iter k 27567450017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1298: u = 7331 + 1298*8192 = 10640547, B = 6128955154, arrivals 88/204. -/
theorem cell12_arrivals :
    iter 88 6128955154 = 1 ∧ iter 204 55160596385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6128955154 ↔ P 55160596385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6128955154 = iter 203 55160596385 := by
  decide +kernel
/-- Cell 13 at j = 1298: u = 3235 + 1298*16384 = 21269667, B = 12251328274, arrivals 178/124. -/
theorem cell13_arrivals :
    iter 178 12251328274 = 1 ∧ iter 124 110261954465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12251328274 ↔ P 110261954465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 12251328274 = iter 177 110261954465 := by
  decide +kernel
/-- Cell 14 at j = 1298: u = 11427 + 1298*32768 = 42544291, B = 24505511698, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 24505511698 = 1 ∧ iter 198 220549605281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24505511698 ↔ P 220549605281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 27662195. -/
theorem cell14_meet : iter 51 24505511698 = iter 51 220549605281 := by
  decide +kernel
/-- Cell 16 at j = 1298: u = 27811 + 1298*131072 = 170159267, B = 98011737874, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 98011737874 = 1 ∧ iter 127 882105640865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98011737874 ↔ P 882105640865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 552561770. -/
theorem cell16_meet : iter 36 98011737874 = iter 36 882105640865 := by
  decide +kernel
/-- Cell 17 at j = 1298: u = 224419 + 1298*262144 = 340487331, B = 196120702738, arrivals 125/174. -/
theorem cell17_arrivals :
    iter 125 196120702738 = 1 ∧ iter 174 1765086324641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196120702738 ↔ P 1765086324641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 196120702738 ≠ iter k 1765086324641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1298: u = 93347 + 1298*524288 = 680619171, B = 392036642578, arrivals 221/183. -/
theorem cell18_arrivals :
    iter 221 392036642578 = 1 ∧ iter 183 3528329783201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392036642578 ↔ P 3528329783201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 392036642578 = iter 220 3528329783201 := by
  decide +kernel
/-- Cell 28 at j = 1298: u = 409824419 + 1298*452984832 = 588384136355, B = 338909262540562, arrivals 356/134. -/
theorem cell28_arrivals :
    iter 356 338909262540562 = 1 ∧ iter 134 3050183362865057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338909262540562 ↔ P 3050183362865057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 355, value 2. -/
theorem cell28_meet : iter 355 338909262540562 = iter 355 3050183362865057 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1298: [2, 3, 4, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5985298 ≠ iter k 53867681 ∧
    iter k 11968786 ≠ iter k 107719073 ∧
    iter k 23935762 ≠ iter k 215421857 ∧
    iter k 3063050002 ≠ iter k 27567450017 ∧
    iter k 196120702738 ≠ iter k 1765086324641 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1298
