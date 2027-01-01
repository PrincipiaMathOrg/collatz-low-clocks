set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3745.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3745, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3745 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3745.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3745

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










/-- Cell 0 at j = 3745: u = 0 + 3745*2 = 7490, B = 4314322, arrivals 138/157. -/
theorem cell0_arrivals :
    iter 138 4314322 = 1 ∧ iter 157 38828897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4314322 ↔ P 38828897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4314322 ≠ iter k 38828897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3745: u = 1 + 3745*4 = 14981, B = 8629138, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 8629138 = 1 ∧ iter 82 77662241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8629138 ↔ P 77662241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 41048. -/
theorem cell1_meet : iter 41 8629138 = iter 41 77662241 := by
  decide +kernel
/-- Cell 2 at j = 3745: u = 7 + 3745*8 = 29967, B = 17261074, arrivals 178/135. -/
theorem cell2_arrivals :
    iter 178 17261074 = 1 ∧ iter 135 155349665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17261074 ↔ P 155349665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17261074 ≠ iter k 155349665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3745: u = 11 + 3745*16 = 59931, B = 34520338, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 34520338 = 1 ∧ iter 160 310683041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34520338 ↔ P 310683041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 47. -/
theorem cell3_meet : iter 94 34520338 = iter 94 310683041 := by
  decide +kernel
/-- Cell 4 at j = 3745: u = 19 + 3745*32 = 119859, B = 69038866, arrivals 180/88. -/
theorem cell4_arrivals :
    iter 180 69038866 = 1 ∧ iter 88 621349793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69038866 ↔ P 621349793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 69038866 = iter 179 621349793 := by
  decide +kernel
/-- Cell 5 at j = 3745: u = 3 + 3745*64 = 239683, B = 138057490, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 138057490 = 1 ∧ iter 162 1242517409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138057490 ↔ P 1242517409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 3740195. -/
theorem cell5_meet : iter 48 138057490 = iter 48 1242517409 := by
  decide +kernel
/-- Cell 6 at j = 3745: u = 99 + 3745*128 = 479459, B = 276168466, arrivals 87/182. -/
theorem cell6_arrivals :
    iter 87 276168466 = 1 ∧ iter 182 2485516193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276168466 ↔ P 2485516193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 276168466 ≠ iter k 2485516193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3745: u = 35 + 3745*256 = 958755, B = 552242962, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 552242962 = 1 ∧ iter 183 4970186657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552242962 ↔ P 4970186657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 82929980. -/
theorem cell7_meet : iter 17 552242962 = iter 17 4970186657 := by
  decide +kernel
/-- Cell 8 at j = 3745: u = 419 + 3745*512 = 1917859, B = 1104686866, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1104686866 = 1 ∧ iter 92 9942181793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104686866 ↔ P 9942181793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 139969802. -/
theorem cell8_meet : iter 22 1104686866 = iter 22 9942181793 := by
  decide +kernel
/-- Cell 9 at j = 3745: u = 675 + 3745*1024 = 3835555, B = 2209279762, arrivals 185/166. -/
theorem cell9_arrivals :
    iter 185 2209279762 = 1 ∧ iter 166 19883517857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2209279762 ↔ P 19883517857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2209279762 ≠ iter k 19883517857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3745: u = 163 + 3745*2048 = 7669923, B = 4417875730, arrivals 94/194. -/
theorem cell10_arrivals :
    iter 94 4417875730 = 1 ∧ iter 194 39760881569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4417875730 ↔ P 39760881569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4417875730 = iter 193 39760881569 := by
  decide +kernel
/-- Cell 11 at j = 3745: u = 1187 + 3745*4096 = 15340707, B = 8836247314, arrivals 225/130. -/
theorem cell11_arrivals :
    iter 225 8836247314 = 1 ∧ iter 130 79526225825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8836247314 ↔ P 79526225825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8836247314 ≠ iter k 79526225825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3745: u = 7331 + 3745*8192 = 30686371, B = 17675349778, arrivals 169/180. -/
theorem cell12_arrivals :
    iter 169 17675349778 = 1 ∧ iter 180 159078148001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17675349778 ↔ P 159078148001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17675349778 ≠ iter k 159078148001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3745: u = 3235 + 3745*16384 = 61361315, B = 35344117522, arrivals 170/216. -/
theorem cell13_arrivals :
    iter 170 35344117522 = 1 ∧ iter 216 318097057697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35344117522 ↔ P 318097057697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 35344117522 = iter 215 318097057697 := by
  decide +kernel
/-- Cell 14 at j = 3745: u = 11427 + 3745*32768 = 122727587, B = 70691090194, arrivals 171/147. -/
theorem cell14_arrivals :
    iter 171 70691090194 = 1 ∧ iter 147 636219811745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70691090194 ↔ P 636219811745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 70691090194 = iter 170 636219811745 := by
  decide +kernel
/-- Cell 16 at j = 3745: u = 27811 + 3745*131072 = 490892451, B = 282754051858, arrivals 135/149. -/
theorem cell16_arrivals :
    iter 135 282754051858 = 1 ∧ iter 149 2544786466721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282754051858 ↔ P 2544786466721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 282754051858 = iter 148 2544786466721 := by
  decide +kernel
/-- Cell 17 at j = 3745: u = 224419 + 3745*262144 = 981953699, B = 565605330706, arrivals 174/350. -/
theorem cell17_arrivals :
    iter 174 565605330706 = 1 ∧ iter 350 5090447976353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565605330706 ↔ P 5090447976353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 349, value 2. -/
theorem cell17_meet : iter 349 565605330706 = iter 349 5090447976353 := by
  decide +kernel
/-- Cell 18 at j = 3745: u = 93347 + 3745*524288 = 1963551907, B = 1131005898514, arrivals 221/183. -/
theorem cell18_arrivals :
    iter 221 1131005898514 = 1 ∧ iter 183 10179053086625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131005898514 ↔ P 10179053086625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1131005898514 = iter 220 10179053086625 := by
  decide +kernel
/-- Cell 28 at j = 3745: u = 409824419 + 3745*452984832 = 1696838020259, B = 977378699669266, arrivals 199/180. -/
theorem cell28_arrivals :
    iter 199 977378699669266 = 1 ∧ iter 180 8796408297023393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977378699669266 ↔ P 8796408297023393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 977378699669266 ≠ iter k 8796408297023393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3745: [0, 2, 6, 9, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4314322 ≠ iter k 38828897 ∧
    iter k 17261074 ≠ iter k 155349665 ∧
    iter k 276168466 ≠ iter k 2485516193 ∧
    iter k 2209279762 ≠ iter k 19883517857 ∧
    iter k 8836247314 ≠ iter k 79526225825 ∧
    iter k 17675349778 ≠ iter k 159078148001 ∧
    iter k 977378699669266 ≠ iter k 8796408297023393 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3745
