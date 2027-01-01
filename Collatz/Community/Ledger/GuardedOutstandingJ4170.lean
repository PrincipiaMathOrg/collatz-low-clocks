set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4170.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4170, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4170 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4170.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4170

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










/-- Cell 0 at j = 4170: u = 0 + 4170*2 = 8340, B = 4803922, arrivals 257/135. -/
theorem cell0_arrivals :
    iter 257 4803922 = 1 ∧ iter 135 43235297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4803922 ↔ P 43235297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 256, value 2. -/
theorem cell0_meet : iter 256 4803922 = iter 256 43235297 := by
  decide +kernel
/-- Cell 1 at j = 4170: u = 1 + 4170*4 = 16681, B = 9608338, arrivals 136/150. -/
theorem cell1_arrivals :
    iter 136 9608338 = 1 ∧ iter 150 86475041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9608338 ↔ P 86475041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 9608338 = iter 149 86475041 := by
  decide +kernel
/-- Cell 2 at j = 4170: u = 7 + 4170*8 = 33367, B = 19219474, arrivals 156/102. -/
theorem cell2_arrivals :
    iter 156 19219474 = 1 ∧ iter 102 172975265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19219474 ↔ P 172975265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 19219474 = iter 155 172975265 := by
  decide +kernel
/-- Cell 3 at j = 4170: u = 11 + 4170*16 = 66731, B = 38437138, arrivals 103/138. -/
theorem cell3_arrivals :
    iter 103 38437138 = 1 ∧ iter 138 345934241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38437138 ↔ P 345934241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38437138 ≠ iter k 345934241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4170: u = 19 + 4170*32 = 133459, B = 76872466, arrivals 158/85. -/
theorem cell4_arrivals :
    iter 158 76872466 = 1 ∧ iter 85 691852193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76872466 ↔ P 691852193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76872466 ≠ iter k 691852193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4170: u = 3 + 4170*64 = 266883, B = 153724690, arrivals 70/170. -/
theorem cell5_arrivals :
    iter 70 153724690 = 1 ∧ iter 170 1383522209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153724690 ↔ P 1383522209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 153724690 = iter 169 1383522209 := by
  decide +kernel
/-- Cell 6 at j = 4170: u = 99 + 4170*128 = 533859, B = 307502866, arrivals 103/106. -/
theorem cell6_arrivals :
    iter 103 307502866 = 1 ∧ iter 106 2767525793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307502866 ↔ P 2767525793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307502866 ≠ iter k 2767525793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4170: u = 35 + 4170*256 = 1067555, B = 614911762, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 614911762 = 1 ∧ iter 104 5534205857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614911762 ↔ P 5534205857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 487505. -/
theorem cell7_meet : iter 42 614911762 = iter 42 5534205857 := by
  decide +kernel
/-- Cell 8 at j = 4170: u = 419 + 4170*512 = 2135459, B = 1230024466, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1230024466 = 1 ∧ iter 124 11070220193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230024466 ↔ P 11070220193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 1187507. -/
theorem cell8_meet : iter 75 1230024466 = iter 75 11070220193 := by
  decide +kernel
/-- Cell 9 at j = 4170: u = 675 + 4170*1024 = 4270755, B = 2459954962, arrivals 266/182. -/
theorem cell9_arrivals :
    iter 266 2459954962 = 1 ∧ iter 182 22139594657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2459954962 ↔ P 22139594657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 265, value 2. -/
theorem cell9_meet : iter 265 2459954962 = iter 265 22139594657 := by
  decide +kernel
/-- Cell 10 at j = 4170: u = 163 + 4170*2048 = 8540323, B = 4919226130, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 4919226130 = 1 ∧ iter 145 44273035169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4919226130 ↔ P 44273035169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 2467955. -/
theorem cell10_meet : iter 49 4919226130 = iter 49 44273035169 := by
  decide +kernel
/-- Cell 11 at j = 4170: u = 1187 + 4170*4096 = 17081507, B = 9838948114, arrivals 176/160. -/
theorem cell11_arrivals :
    iter 176 9838948114 = 1 ∧ iter 160 88550533025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9838948114 ↔ P 88550533025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9838948114 = iter 175 88550533025 := by
  decide +kernel
/-- Cell 12 at j = 4170: u = 7331 + 4170*8192 = 34167971, B = 19680751378, arrivals 177/147. -/
theorem cell12_arrivals :
    iter 177 19680751378 = 1 ∧ iter 147 177126762401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19680751378 ↔ P 177126762401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 19680751378 = iter 176 177126762401 := by
  decide +kernel
/-- Cell 13 at j = 4170: u = 3235 + 4170*16384 = 68324515, B = 39354920722, arrivals 110/129. -/
theorem cell13_arrivals :
    iter 110 39354920722 = 1 ∧ iter 129 354194286497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39354920722 ↔ P 354194286497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39354920722 ≠ iter k 354194286497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4170: u = 11427 + 4170*32768 = 136653987, B = 78712696594, arrivals 141/149. -/
theorem cell14_arrivals :
    iter 141 78712696594 = 1 ∧ iter 149 708414269345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78712696594 ↔ P 708414269345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 148, value 2. -/
theorem cell14_meet : iter 148 78712696594 = iter 148 708414269345 := by
  decide +kernel
/-- Cell 16 at j = 4170: u = 27811 + 4170*131072 = 546598051, B = 314840477458, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 314840477458 = 1 ∧ iter 165 2833564297121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314840477458 ↔ P 2833564297121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 12021743. -/
theorem cell16_meet : iter 86 314840477458 = iter 86 2833564297121 := by
  decide +kernel
/-- Cell 17 at j = 4170: u = 224419 + 4170*262144 = 1093364899, B = 629778181906, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 629778181906 = 1 ∧ iter 152 5668003637153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629778181906 ↔ P 5668003637153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 236. -/
theorem cell17_meet : iter 128 629778181906 = iter 128 5668003637153 := by
  decide +kernel
/-- Cell 18 at j = 4170: u = 93347 + 4170*524288 = 2186374307, B = 1259351600914, arrivals 167/183. -/
theorem cell18_arrivals :
    iter 167 1259351600914 = 1 ∧ iter 183 11334164408225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259351600914 ↔ P 11334164408225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1259351600914 = iter 182 11334164408225 := by
  decide +kernel
/-- Cell 28 at j = 4170: u = 409824419 + 4170*452984832 = 1889356573859, B = 1088269386542866, arrivals 204/234. -/
theorem cell28_arrivals :
    iter 204 1088269386542866 = 1 ∧ iter 234 9794424478885793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088269386542866 ↔ P 9794424478885793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1088269386542866 = iter 233 9794424478885793 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4170: [3, 4, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38437138 ≠ iter k 345934241 ∧
    iter k 76872466 ≠ iter k 691852193 ∧
    iter k 307502866 ≠ iter k 2767525793 ∧
    iter k 39354920722 ≠ iter k 354194286497 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4170
