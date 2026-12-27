set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1412.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1412, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1412 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1412.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1412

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










/-- Cell 0 at j = 1412: u = 0 + 1412*2 = 2824, B = 1626706, arrivals 154/78. -/
theorem cell0_arrivals :
    iter 154 1626706 = 1 ∧ iter 78 14640353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1626706 ↔ P 14640353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1626706 = iter 153 14640353 := by
  decide +kernel
/-- Cell 1 at j = 1412: u = 1 + 1412*4 = 5649, B = 3253906, arrivals 147/201. -/
theorem cell1_arrivals :
    iter 147 3253906 = 1 ∧ iter 201 29285153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3253906 ↔ P 29285153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 200, value 2. -/
theorem cell1_meet : iter 200 3253906 = iter 200 29285153 := by
  decide +kernel
/-- Cell 2 at j = 1412: u = 7 + 1412*8 = 11303, B = 6510610, arrivals 137/110. -/
theorem cell2_arrivals :
    iter 137 6510610 = 1 ∧ iter 110 58595489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6510610 ↔ P 58595489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6510610 ≠ iter k 58595489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1412: u = 11 + 1412*16 = 22603, B = 13019410, arrivals 222/241. -/
theorem cell3_arrivals :
    iter 222 13019410 = 1 ∧ iter 241 117174689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13019410 ↔ P 117174689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13019410 ≠ iter k 117174689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1412: u = 19 + 1412*32 = 45203, B = 26037010, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 26037010 = 1 ∧ iter 177 234333089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26037010 ↔ P 234333089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 549839. -/
theorem cell4_meet : iter 23 26037010 = iter 23 234333089 := by
  decide +kernel
/-- Cell 5 at j = 1412: u = 3 + 1412*64 = 90371, B = 52053778, arrivals 140/167. -/
theorem cell5_arrivals :
    iter 140 52053778 = 1 ∧ iter 167 468484001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52053778 ↔ P 468484001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52053778 ≠ iter k 468484001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1412: u = 99 + 1412*128 = 180835, B = 104161042, arrivals 84/84. -/
theorem cell6_arrivals :
    iter 84 104161042 = 1 ∧ iter 84 937449377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104161042 ↔ P 937449377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 824861. -/
theorem cell6_meet : iter 26 104161042 = iter 26 937449377 := by
  decide +kernel
/-- Cell 7 at j = 1412: u = 35 + 1412*256 = 361507, B = 208228114, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 208228114 = 1 ∧ iter 161 1874053025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208228114 ↔ P 1874053025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20846324. -/
theorem cell7_meet : iter 16 208228114 = iter 16 1874053025 := by
  decide +kernel
/-- Cell 8 at j = 1412: u = 419 + 1412*512 = 723363, B = 416657170, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 416657170 = 1 ∧ iter 143 3749914529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416657170 ↔ P 3749914529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 2348993. -/
theorem cell8_meet : iter 36 416657170 = iter 36 3749914529 := by
  decide +kernel
/-- Cell 9 at j = 1412: u = 675 + 1412*1024 = 1446563, B = 833220370, arrivals 144/182. -/
theorem cell9_arrivals :
    iter 144 833220370 = 1 ∧ iter 182 7498983329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833220370 ↔ P 7498983329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 833220370 = iter 181 7498983329 := by
  decide +kernel
/-- Cell 10 at j = 1412: u = 163 + 1412*2048 = 2891939, B = 1665756946, arrivals 126/172. -/
theorem cell10_arrivals :
    iter 126 1665756946 = 1 ∧ iter 172 14991812513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1665756946 ↔ P 14991812513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1665756946 = iter 171 14991812513 := by
  decide +kernel
/-- Cell 11 at j = 1412: u = 1187 + 1412*4096 = 5784739, B = 3332009746, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 3332009746 = 1 ∧ iter 173 29988087713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3332009746 ↔ P 29988087713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 178108733. -/
theorem cell11_meet : iter 28 3332009746 = iter 28 29988087713 := by
  decide +kernel
/-- Cell 12 at j = 1412: u = 7331 + 1412*8192 = 11574435, B = 6666874642, arrivals 128/158. -/
theorem cell12_arrivals :
    iter 128 6666874642 = 1 ∧ iter 158 60001871777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6666874642 ↔ P 60001871777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 6666874642 = iter 157 60001871777 := by
  decide +kernel
/-- Cell 13 at j = 1412: u = 3235 + 1412*16384 = 23137443, B = 13327167250, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 13327167250 = 1 ∧ iter 129 119944505249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13327167250 ↔ P 119944505249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 18783677. -/
theorem cell13_meet : iter 38 13327167250 = iter 38 119944505249 := by
  decide +kernel
/-- Cell 14 at j = 1412: u = 11427 + 1412*32768 = 46279843, B = 26657189650, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 26657189650 = 1 ∧ iter 176 239914706849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26657189650 ↔ P 239914706849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2045. -/
theorem cell14_meet : iter 133 26657189650 = iter 133 239914706849 := by
  decide +kernel
/-- Cell 16 at j = 1412: u = 27811 + 1412*131072 = 185101475, B = 106618449682, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 106618449682 = 1 ∧ iter 178 959566047137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106618449682 ↔ P 959566047137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 127, value 2153. -/
theorem cell16_meet : iter 127 106618449682 = iter 127 959566047137 := by
  decide +kernel
/-- Cell 17 at j = 1412: u = 224419 + 1412*262144 = 370371747, B = 213334126354, arrivals 179/190. -/
theorem cell17_arrivals :
    iter 179 213334126354 = 1 ∧ iter 190 1920007137185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213334126354 ↔ P 1920007137185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 213334126354 ≠ iter k 1920007137185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1412: u = 93347 + 1412*524288 = 740388003, B = 426463489810, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 426463489810 = 1 ∧ iter 180 3838171408289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426463489810 ↔ P 3838171408289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 3827. -/
theorem cell18_meet : iter 125 426463489810 = iter 125 3838171408289 := by
  decide +kernel
/-- Cell 28 at j = 1412: u = 409824419 + 1412*452984832 = 640024407203, B = 368654058549010, arrivals 242/223. -/
theorem cell28_arrivals :
    iter 242 368654058549010 = 1 ∧ iter 223 3317886526941089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368654058549010 ↔ P 3317886526941089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 368654058549010 ≠ iter k 3317886526941089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1412: [2, 3, 5, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6510610 ≠ iter k 58595489 ∧
    iter k 13019410 ≠ iter k 117174689 ∧
    iter k 52053778 ≠ iter k 468484001 ∧
    iter k 213334126354 ≠ iter k 1920007137185 ∧
    iter k 368654058549010 ≠ iter k 3317886526941089 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1412
