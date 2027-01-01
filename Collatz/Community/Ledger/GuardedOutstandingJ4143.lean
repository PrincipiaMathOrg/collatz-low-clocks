set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4143.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4143, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4143 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4143.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4143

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










/-- Cell 0 at j = 4143: u = 0 + 4143*2 = 8286, B = 4772818, arrivals 146/73. -/
theorem cell0_arrivals :
    iter 146 4772818 = 1 ∧ iter 73 42955361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4772818 ↔ P 42955361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4772818 ≠ iter k 42955361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4143: u = 1 + 4143*4 = 16573, B = 9546130, arrivals 52/136. -/
theorem cell1_arrivals :
    iter 52 9546130 = 1 ∧ iter 136 85915169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9546130 ↔ P 85915169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9546130 = iter 135 85915169 := by
  decide +kernel
/-- Cell 2 at j = 4143: u = 7 + 4143*8 = 33151, B = 19095058, arrivals 129/102. -/
theorem cell2_arrivals :
    iter 129 19095058 = 1 ∧ iter 102 171855521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19095058 ↔ P 171855521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19095058 ≠ iter k 171855521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4143: u = 11 + 4143*16 = 66299, B = 38188306, arrivals 130/149. -/
theorem cell3_arrivals :
    iter 130 38188306 = 1 ∧ iter 149 343694753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38188306 ↔ P 343694753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38188306 ≠ iter k 343694753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4143: u = 19 + 4143*32 = 132595, B = 76374802, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 76374802 = 1 ∧ iter 150 687373217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76374802 ↔ P 687373217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 1460. -/
theorem cell4_meet : iter 87 76374802 = iter 87 687373217 := by
  decide +kernel
/-- Cell 5 at j = 4143: u = 3 + 4143*64 = 265155, B = 152729362, arrivals 178/159. -/
theorem cell5_arrivals :
    iter 178 152729362 = 1 ∧ iter 159 1374564257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152729362 ↔ P 1374564257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152729362 ≠ iter k 1374564257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4143: u = 99 + 4143*128 = 530403, B = 305512210, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 305512210 = 1 ∧ iter 106 2749609889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305512210 ↔ P 2749609889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 9677513. -/
theorem cell6_meet : iter 24 305512210 = iter 24 2749609889 := by
  decide +kernel
/-- Cell 7 at j = 4143: u = 35 + 4143*256 = 1060643, B = 610930450, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 610930450 = 1 ∧ iter 153 5498374049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610930450 ↔ P 5498374049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 137614565. -/
theorem cell7_meet : iter 18 610930450 = iter 18 5498374049 := by
  decide +kernel
/-- Cell 8 at j = 4143: u = 419 + 4143*512 = 2121635, B = 1222061842, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1222061842 = 1 ∧ iter 181 10998556577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222061842 ↔ P 10998556577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 36744698. -/
theorem cell8_meet : iter 32 1222061842 = iter 32 10998556577 := by
  decide +kernel
/-- Cell 9 at j = 4143: u = 675 + 4143*1024 = 4243107, B = 2444029714, arrivals 82/144. -/
theorem cell9_arrivals :
    iter 82 2444029714 = 1 ∧ iter 144 21996267425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2444029714 ↔ P 21996267425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 2444029714 = iter 143 21996267425 := by
  decide +kernel
/-- Cell 10 at j = 4143: u = 163 + 4143*2048 = 8485027, B = 4887375634, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 4887375634 = 1 ∧ iter 164 43986380705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4887375634 ↔ P 43986380705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 49151. -/
theorem cell10_meet : iter 80 4887375634 = iter 80 43986380705 := by
  decide +kernel
/-- Cell 11 at j = 4143: u = 1187 + 4143*4096 = 16970915, B = 9775247122, arrivals 146/195. -/
theorem cell11_arrivals :
    iter 146 9775247122 = 1 ∧ iter 195 87977224097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9775247122 ↔ P 87977224097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9775247122 ≠ iter k 87977224097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4143: u = 7331 + 4143*8192 = 33946787, B = 19553349394, arrivals 112/223. -/
theorem cell12_arrivals :
    iter 112 19553349394 = 1 ∧ iter 223 175980144545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19553349394 ↔ P 175980144545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19553349394 ≠ iter k 175980144545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4143: u = 3235 + 4143*16384 = 67882147, B = 39100116754, arrivals 159/148. -/
theorem cell13_arrivals :
    iter 159 39100116754 = 1 ∧ iter 148 351901050785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39100116754 ↔ P 351901050785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39100116754 ≠ iter k 351901050785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4143: u = 11427 + 4143*32768 = 135769251, B = 78203088658, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 78203088658 = 1 ∧ iter 149 703827797921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78203088658 ↔ P 703827797921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 209. -/
theorem cell14_meet : iter 122 78203088658 = iter 122 703827797921 := by
  decide +kernel
/-- Cell 16 at j = 4143: u = 27811 + 4143*131072 = 543059107, B = 312802045714, arrivals 170/124. -/
theorem cell16_arrivals :
    iter 170 312802045714 = 1 ∧ iter 124 2815218411425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312802045714 ↔ P 2815218411425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 312802045714 = iter 169 2815218411425 := by
  decide +kernel
/-- Cell 17 at j = 4143: u = 224419 + 4143*262144 = 1086287011, B = 625701318418, arrivals 152/171. -/
theorem cell17_arrivals :
    iter 152 625701318418 = 1 ∧ iter 171 5631311865761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625701318418 ↔ P 5631311865761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 625701318418 ≠ iter k 5631311865761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4143: u = 93347 + 4143*524288 = 2172218531, B = 1251197873938, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 1251197873938 = 1 ∧ iter 172 11260780865441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251197873938 ↔ P 11260780865441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 88273199. -/
theorem cell18_meet : iter 55 1251197873938 = iter 55 11260780865441 := by
  decide +kernel
/-- Cell 28 at j = 4143: u = 409824419 + 4143*452984832 = 1877125983395, B = 1081224566435602, arrivals 234/196. -/
theorem cell28_arrivals :
    iter 234 1081224566435602 = 1 ∧ iter 196 9731021097920417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081224566435602 ↔ P 9731021097920417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1081224566435602 = iter 233 9731021097920417 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4143: [0, 2, 3, 5, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4772818 ≠ iter k 42955361 ∧
    iter k 19095058 ≠ iter k 171855521 ∧
    iter k 38188306 ≠ iter k 343694753 ∧
    iter k 152729362 ≠ iter k 1374564257 ∧
    iter k 9775247122 ≠ iter k 87977224097 ∧
    iter k 19553349394 ≠ iter k 175980144545 ∧
    iter k 39100116754 ≠ iter k 351901050785 ∧
    iter k 625701318418 ≠ iter k 5631311865761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4143
