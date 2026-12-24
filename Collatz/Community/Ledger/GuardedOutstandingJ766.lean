set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 766.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 766, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 766 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 766.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ766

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










/-- Cell 0 at j = 766: u = 0 + 766*2 = 1532, B = 882514, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 882514 = 1 ∧ iter 85 7942625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882514 ↔ P 7942625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 70, value 38. -/
theorem cell0_meet : iter 70 882514 = iter 70 7942625 := by
  decide +kernel
/-- Cell 1 at j = 766: u = 1 + 766*4 = 3065, B = 1765522, arrivals 143/67. -/
theorem cell1_arrivals :
    iter 143 1765522 = 1 ∧ iter 67 15889697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1765522 ↔ P 15889697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 1765522 = iter 142 15889697 := by
  decide +kernel
/-- Cell 2 at j = 766: u = 7 + 766*8 = 6135, B = 3533842, arrivals 106/144. -/
theorem cell2_arrivals :
    iter 106 3533842 = 1 ∧ iter 144 31804577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3533842 ↔ P 31804577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 3533842 = iter 143 31804577 := by
  decide +kernel
/-- Cell 3 at j = 766: u = 11 + 766*16 = 12267, B = 7065874, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 7065874 = 1 ∧ iter 88 63592865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7065874 ↔ P 63592865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 38. -/
theorem cell3_meet : iter 73 7065874 = iter 73 63592865 := by
  decide +kernel
/-- Cell 4 at j = 766: u = 19 + 766*32 = 24531, B = 14129938, arrivals 100/89. -/
theorem cell4_arrivals :
    iter 100 14129938 = 1 ∧ iter 89 127169441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14129938 ↔ P 127169441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14129938 ≠ iter k 127169441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 766: u = 3 + 766*64 = 49027, B = 28239634, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 28239634 = 1 ∧ iter 90 254156705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28239634 ↔ P 254156705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 200. -/
theorem cell5_meet : iter 71 28239634 = iter 71 254156705 := by
  decide +kernel
/-- Cell 6 at j = 766: u = 99 + 766*128 = 98147, B = 56532754, arrivals 72/129. -/
theorem cell6_arrivals :
    iter 72 56532754 = 1 ∧ iter 129 508794785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56532754 ↔ P 508794785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 56532754 ≠ iter k 508794785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 766: u = 35 + 766*256 = 196131, B = 112971538, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 112971538 = 1 ∧ iter 195 1016743841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112971538 ↔ P 1016743841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 57, value 161399. -/
theorem cell7_meet : iter 57 112971538 = iter 57 1016743841 := by
  decide +kernel
/-- Cell 8 at j = 766: u = 419 + 766*512 = 392611, B = 226144018, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 226144018 = 1 ∧ iter 93 2035296161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226144018 ↔ P 2035296161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 25469930. -/
theorem cell8_meet : iter 19 226144018 = iter 19 2035296161 := by
  decide +kernel
/-- Cell 9 at j = 766: u = 675 + 766*1024 = 785059, B = 452194066, arrivals 132/94. -/
theorem cell9_arrivals :
    iter 132 452194066 = 1 ∧ iter 94 4069746593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452194066 ↔ P 4069746593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 2. -/
theorem cell9_meet : iter 131 452194066 = iter 131 4069746593 := by
  decide +kernel
/-- Cell 10 at j = 766: u = 163 + 766*2048 = 1568931, B = 903704338, arrivals 106/125. -/
theorem cell10_arrivals :
    iter 106 903704338 = 1 ∧ iter 125 8133339041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903704338 ↔ P 8133339041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 903704338 ≠ iter k 8133339041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 766: u = 1187 + 766*4096 = 3138723, B = 1807904530, arrivals 172/153. -/
theorem cell11_arrivals :
    iter 172 1807904530 = 1 ∧ iter 153 16271140769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1807904530 ↔ P 16271140769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1807904530 ≠ iter k 16271140769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 766: u = 7331 + 766*8192 = 6282403, B = 3618664210, arrivals 108/219. -/
theorem cell12_arrivals :
    iter 108 3618664210 = 1 ∧ iter 219 32567977889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3618664210 ↔ P 32567977889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3618664210 ≠ iter k 32567977889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 766: u = 3235 + 766*16384 = 12553379, B = 7230746386, arrivals 209/209. -/
theorem cell13_arrivals :
    iter 209 7230746386 = 1 ∧ iter 209 65076717473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7230746386 ↔ P 65076717473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 77389526. -/
theorem cell13_meet : iter 43 7230746386 = iter 43 65076717473 := by
  decide +kernel
/-- Cell 14 at j = 766: u = 11427 + 766*32768 = 25111715, B = 14464347922, arrivals 99/175. -/
theorem cell14_arrivals :
    iter 99 14464347922 = 1 ∧ iter 175 130179131297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14464347922 ↔ P 130179131297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 14464347922 = iter 174 130179131297 := by
  decide +kernel
/-- Cell 16 at j = 766: u = 27811 + 766*131072 = 100428963, B = 57847082770, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 57847082770 = 1 ∧ iter 177 520623744929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57847082770 ↔ P 520623744929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 2149751. -/
theorem cell16_meet : iter 48 57847082770 = iter 48 520623744929 := by
  decide +kernel
/-- Cell 17 at j = 766: u = 224419 + 766*262144 = 201026723, B = 115791392530, arrivals 167/178. -/
theorem cell17_arrivals :
    iter 167 115791392530 = 1 ∧ iter 178 1042122532769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115791392530 ↔ P 1042122532769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 115791392530 ≠ iter k 1042122532769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 766: u = 93347 + 766*524288 = 401697955, B = 231378022162, arrivals 149/187. -/
theorem cell18_arrivals :
    iter 149 231378022162 = 1 ∧ iter 187 2082402199457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231378022162 ↔ P 2082402199457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 231378022162 = iter 186 2082402199457 := by
  decide +kernel
/-- Cell 28 at j = 766: u = 409824419 + 766*452984832 = 347396205731, B = 200100214501138, arrivals 173/287. -/
theorem cell28_arrivals :
    iter 173 200100214501138 = 1 ∧ iter 287 1800901930510241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200100214501138 ↔ P 1800901930510241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 200100214501138 = iter 286 1800901930510241 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 766: [4, 6, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14129938 ≠ iter k 127169441 ∧
    iter k 56532754 ≠ iter k 508794785 ∧
    iter k 903704338 ≠ iter k 8133339041 ∧
    iter k 1807904530 ≠ iter k 16271140769 ∧
    iter k 3618664210 ≠ iter k 32567977889 ∧
    iter k 115791392530 ≠ iter k 1042122532769 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ766
