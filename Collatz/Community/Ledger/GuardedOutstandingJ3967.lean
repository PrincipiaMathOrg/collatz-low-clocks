set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3967.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3967, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3967 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3967.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3967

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










/-- Cell 0 at j = 3967: u = 0 + 3967*2 = 7934, B = 4570066, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4570066 = 1 ∧ iter 119 41130593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4570066 ↔ P 41130593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 257357. -/
theorem cell0_meet : iter 20 4570066 = iter 20 41130593 := by
  decide +kernel
/-- Cell 1 at j = 3967: u = 1 + 3967*4 = 15869, B = 9140626, arrivals 120/147. -/
theorem cell1_arrivals :
    iter 120 9140626 = 1 ∧ iter 147 82265633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9140626 ↔ P 82265633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9140626 ≠ iter k 82265633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3967: u = 7 + 3967*8 = 31743, B = 18284050, arrivals 64/129. -/
theorem cell2_arrivals :
    iter 64 18284050 = 1 ∧ iter 129 164556449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18284050 ↔ P 164556449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18284050 ≠ iter k 164556449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3967: u = 11 + 3967*16 = 63483, B = 36566290, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36566290 = 1 ∧ iter 168 329096609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36566290 ↔ P 329096609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 347879. -/
theorem cell3_meet : iter 40 36566290 = iter 40 329096609 := by
  decide +kernel
/-- Cell 4 at j = 3967: u = 19 + 3967*32 = 126963, B = 73130770, arrivals 131/150. -/
theorem cell4_arrivals :
    iter 131 73130770 = 1 ∧ iter 150 658176929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73130770 ↔ P 658176929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73130770 ≠ iter k 658176929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3967: u = 3 + 3967*64 = 253891, B = 146241298, arrivals 159/189. -/
theorem cell5_arrivals :
    iter 159 146241298 = 1 ∧ iter 189 1316171681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146241298 ↔ P 1316171681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 146241298 = iter 188 1316171681 := by
  decide +kernel
/-- Cell 6 at j = 3967: u = 99 + 3967*128 = 507875, B = 292536082, arrivals 179/163. -/
theorem cell6_arrivals :
    iter 179 292536082 = 1 ∧ iter 163 2632824737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292536082 ↔ P 2632824737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 292536082 = iter 178 2632824737 := by
  decide +kernel
/-- Cell 7 at j = 3967: u = 35 + 3967*256 = 1015587, B = 584978194, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 584978194 = 1 ∧ iter 172 5264803745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584978194 ↔ P 5264803745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 131768714. -/
theorem cell7_meet : iter 18 584978194 = iter 18 5264803745 := by
  decide +kernel
/-- Cell 8 at j = 3967: u = 419 + 3967*512 = 2031523, B = 1170157330, arrivals 162/181. -/
theorem cell8_arrivals :
    iter 162 1170157330 = 1 ∧ iter 181 10531415969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170157330 ↔ P 10531415969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1170157330 ≠ iter k 10531415969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3967: u = 675 + 3967*1024 = 4062883, B = 2340220690, arrivals 166/163. -/
theorem cell9_arrivals :
    iter 166 2340220690 = 1 ∧ iter 163 21061986209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2340220690 ↔ P 21061986209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2340220690 ≠ iter k 21061986209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3967: u = 163 + 3967*2048 = 8124579, B = 4679757586, arrivals 175/183. -/
theorem cell10_arrivals :
    iter 175 4679757586 = 1 ∧ iter 183 42117818273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4679757586 ↔ P 42117818273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4679757586 = iter 182 42117818273 := by
  decide +kernel
/-- Cell 11 at j = 3967: u = 1187 + 3967*4096 = 16250019, B = 9360011026, arrivals 68/184. -/
theorem cell11_arrivals :
    iter 68 9360011026 = 1 ∧ iter 184 84240099233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9360011026 ↔ P 84240099233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9360011026 = iter 183 84240099233 := by
  decide +kernel
/-- Cell 12 at j = 3967: u = 7331 + 3967*8192 = 32504995, B = 18722877202, arrivals 242/223. -/
theorem cell12_arrivals :
    iter 242 18722877202 = 1 ∧ iter 223 168505894817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18722877202 ↔ P 168505894817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18722877202 ≠ iter k 168505894817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3967: u = 3235 + 3967*16384 = 64998563, B = 37439172370, arrivals 205/186. -/
theorem cell13_arrivals :
    iter 205 37439172370 = 1 ∧ iter 186 336952551329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37439172370 ↔ P 336952551329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37439172370 ≠ iter k 336952551329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3967: u = 11427 + 3967*32768 = 130002083, B = 74881199890, arrivals 206/187. -/
theorem cell14_arrivals :
    iter 206 74881199890 = 1 ∧ iter 187 673930799009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74881199890 ↔ P 673930799009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74881199890 ≠ iter k 673930799009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3967: u = 27811 + 3967*131072 = 519990435, B = 299514490642, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 299514490642 = 1 ∧ iter 189 2695630415777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299514490642 ↔ P 2695630415777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 118, value 12737. -/
theorem cell16_meet : iter 118 299514490642 = iter 118 2695630415777 := by
  decide +kernel
/-- Cell 17 at j = 3967: u = 224419 + 3967*262144 = 1040149667, B = 599126208274, arrivals 174/247. -/
theorem cell17_arrivals :
    iter 174 599126208274 = 1 ∧ iter 247 5392135874465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599126208274 ↔ P 5392135874465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 599126208274 ≠ iter k 5392135874465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3967: u = 93347 + 3967*524288 = 2079943843, B = 1198047653650, arrivals 191/267. -/
theorem cell18_arrivals :
    iter 191 1198047653650 = 1 ∧ iter 267 10782428882849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198047653650 ↔ P 10782428882849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 1198047653650 = iter 266 10782428882849 := by
  decide +kernel
/-- Cell 28 at j = 3967: u = 409824419 + 3967*452984832 = 1797400652963, B = 1035302776106770, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1035302776106770 = 1 ∧ iter 253 9317724984960929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035302776106770 ↔ P 9317724984960929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 2056614428. -/
theorem cell28_meet : iter 76 1035302776106770 = iter 76 9317724984960929 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3967: [1, 2, 4, 8, 9, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9140626 ≠ iter k 82265633 ∧
    iter k 18284050 ≠ iter k 164556449 ∧
    iter k 73130770 ≠ iter k 658176929 ∧
    iter k 1170157330 ≠ iter k 10531415969 ∧
    iter k 2340220690 ≠ iter k 21061986209 ∧
    iter k 18722877202 ≠ iter k 168505894817 ∧
    iter k 37439172370 ≠ iter k 336952551329 ∧
    iter k 74881199890 ≠ iter k 673930799009 ∧
    iter k 599126208274 ≠ iter k 5392135874465 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3967
