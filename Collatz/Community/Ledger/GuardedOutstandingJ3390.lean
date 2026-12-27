set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3390.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3390, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3390 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3390.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3390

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










/-- Cell 0 at j = 3390: u = 0 + 3390*2 = 6780, B = 3905362, arrivals 49/160. -/
theorem cell0_arrivals :
    iter 49 3905362 = 1 ∧ iter 160 35148257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3905362 ↔ P 35148257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3905362 ≠ iter k 35148257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3390: u = 1 + 3390*4 = 13561, B = 7811218, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7811218 = 1 ∧ iter 161 70300961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7811218 ↔ P 70300961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 49, value 1307. -/
theorem cell1_meet : iter 49 7811218 = iter 49 70300961 := by
  decide +kernel
/-- Cell 2 at j = 3390: u = 7 + 3390*8 = 27127, B = 15625234, arrivals 151/132. -/
theorem cell2_arrivals :
    iter 151 15625234 = 1 ∧ iter 132 140627105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15625234 ↔ P 140627105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15625234 ≠ iter k 140627105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3390: u = 11 + 3390*16 = 54251, B = 31248658, arrivals 163/152. -/
theorem cell3_arrivals :
    iter 163 31248658 = 1 ∧ iter 152 281237921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31248658 ↔ P 281237921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31248658 ≠ iter k 281237921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3390: u = 19 + 3390*32 = 108499, B = 62495506, arrivals 88/91. -/
theorem cell4_arrivals :
    iter 88 62495506 = 1 ∧ iter 91 562459553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62495506 ↔ P 562459553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62495506 ≠ iter k 562459553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3390: u = 3 + 3390*64 = 216963, B = 124970770, arrivals 249/192. -/
theorem cell5_arrivals :
    iter 249 124970770 = 1 ∧ iter 192 1124736929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124970770 ↔ P 1124736929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124970770 ≠ iter k 1124736929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3390: u = 99 + 3390*128 = 434019, B = 249995026, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 249995026 = 1 ∧ iter 155 2249955233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249995026 ↔ P 2249955233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 7918931. -/
theorem cell6_meet : iter 24 249995026 = iter 24 2249955233 := by
  decide +kernel
/-- Cell 7 at j = 3390: u = 35 + 3390*256 = 867875, B = 499896082, arrivals 167/121. -/
theorem cell7_arrivals :
    iter 167 499896082 = 1 ∧ iter 121 4499064737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499896082 ↔ P 4499064737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 499896082 = iter 166 4499064737 := by
  decide +kernel
/-- Cell 8 at j = 3390: u = 419 + 3390*512 = 1736099, B = 999993106, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 999993106 = 1 ∧ iter 209 8999937953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999993106 ↔ P 8999937953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 112626254. -/
theorem cell8_meet : iter 19 999993106 = iter 19 8999937953 := by
  decide +kernel
/-- Cell 9 at j = 3390: u = 675 + 3390*1024 = 3472035, B = 1999892242, arrivals 96/142. -/
theorem cell9_arrivals :
    iter 96 1999892242 = 1 ∧ iter 142 17999030177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1999892242 ↔ P 17999030177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1999892242 = iter 141 17999030177 := by
  decide +kernel
/-- Cell 10 at j = 3390: u = 163 + 3390*2048 = 6942883, B = 3999100690, arrivals 59/143. -/
theorem cell10_arrivals :
    iter 59 3999100690 = 1 ∧ iter 143 35991906209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3999100690 ↔ P 35991906209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3999100690 = iter 142 35991906209 := by
  decide +kernel
/-- Cell 11 at j = 3390: u = 1187 + 3390*4096 = 13886627, B = 7998697234, arrivals 114/144. -/
theorem cell11_arrivals :
    iter 114 7998697234 = 1 ∧ iter 144 71988275105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7998697234 ↔ P 71988275105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7998697234 = iter 143 71988275105 := by
  decide +kernel
/-- Cell 12 at j = 3390: u = 7331 + 3390*8192 = 27778211, B = 16000249618, arrivals 172/145. -/
theorem cell12_arrivals :
    iter 172 16000249618 = 1 ∧ iter 145 144002246561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16000249618 ↔ P 144002246561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16000249618 ≠ iter k 144002246561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3390: u = 3235 + 3390*16384 = 55544995, B = 31993917202, arrivals 146/116. -/
theorem cell13_arrivals :
    iter 146 31993917202 = 1 ∧ iter 116 287945254817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31993917202 ↔ P 287945254817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 31993917202 = iter 145 287945254817 := by
  decide +kernel
/-- Cell 14 at j = 3390: u = 11427 + 3390*32768 = 111094947, B = 63990689554, arrivals 174/147. -/
theorem cell14_arrivals :
    iter 174 63990689554 = 1 ∧ iter 147 575916205985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63990689554 ↔ P 575916205985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63990689554 ≠ iter k 575916205985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3390: u = 27811 + 3390*131072 = 444361891, B = 255952449298, arrivals 103/103. -/
theorem cell16_arrivals :
    iter 103 255952449298 = 1 ∧ iter 103 2303572043681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255952449298 ↔ P 2303572043681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 1428392. -/
theorem cell16_meet : iter 65 255952449298 = iter 65 2303572043681 := by
  decide +kernel
/-- Cell 17 at j = 3390: u = 224419 + 3390*262144 = 888892579, B = 512002125586, arrivals 158/242. -/
theorem cell17_arrivals :
    iter 158 512002125586 = 1 ∧ iter 242 4608019130273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512002125586 ↔ P 4608019130273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 512002125586 = iter 241 4608019130273 := by
  decide +kernel
/-- Cell 18 at j = 3390: u = 93347 + 3390*524288 = 1777429667, B = 1023799488274, arrivals 167/289. -/
theorem cell18_arrivals :
    iter 167 1023799488274 = 1 ∧ iter 289 9214195394465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023799488274 ↔ P 9214195394465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 288, value 2. -/
theorem cell18_meet : iter 288 1023799488274 = iter 288 9214195394465 := by
  decide +kernel
/-- Cell 28 at j = 3390: u = 409824419 + 3390*452984832 = 1536028404899, B = 884752361221906, arrivals 210/259. -/
theorem cell28_arrivals :
    iter 210 884752361221906 = 1 ∧ iter 259 7962771250997153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884752361221906 ↔ P 7962771250997153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 884752361221906 ≠ iter k 7962771250997153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3390: [0, 2, 3, 4, 5, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3905362 ≠ iter k 35148257 ∧
    iter k 15625234 ≠ iter k 140627105 ∧
    iter k 31248658 ≠ iter k 281237921 ∧
    iter k 62495506 ≠ iter k 562459553 ∧
    iter k 124970770 ≠ iter k 1124736929 ∧
    iter k 16000249618 ≠ iter k 144002246561 ∧
    iter k 63990689554 ≠ iter k 575916205985 ∧
    iter k 884752361221906 ≠ iter k 7962771250997153 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3390
