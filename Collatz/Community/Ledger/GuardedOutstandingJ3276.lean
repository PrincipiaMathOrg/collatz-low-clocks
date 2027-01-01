set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3276.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3276, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3276 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3276.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3276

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










/-- Cell 0 at j = 3276: u = 0 + 3276*2 = 6552, B = 3774034, arrivals 103/76. -/
theorem cell0_arrivals :
    iter 103 3774034 = 1 ∧ iter 76 33966305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3774034 ↔ P 33966305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3774034 ≠ iter k 33966305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3276: u = 1 + 3276*4 = 13105, B = 7548562, arrivals 104/142. -/
theorem cell1_arrivals :
    iter 104 7548562 = 1 ∧ iter 142 67937057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7548562 ↔ P 67937057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7548562 = iter 141 67937057 := by
  decide +kernel
/-- Cell 2 at j = 3276: u = 7 + 3276*8 = 26215, B = 15099922, arrivals 181/154. -/
theorem cell2_arrivals :
    iter 181 15099922 = 1 ∧ iter 154 135899297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15099922 ↔ P 135899297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15099922 ≠ iter k 135899297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3276: u = 11 + 3276*16 = 52427, B = 30198034, arrivals 247/182. -/
theorem cell3_arrivals :
    iter 247 30198034 = 1 ∧ iter 182 271782305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30198034 ↔ P 271782305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30198034 ≠ iter k 271782305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3276: u = 19 + 3276*32 = 104851, B = 60394258, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 60394258 = 1 ∧ iter 110 543548321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60394258 ↔ P 543548321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 1700507. -/
theorem cell4_meet : iter 21 60394258 = iter 21 543548321 := by
  decide +kernel
/-- Cell 5 at j = 3276: u = 3 + 3276*64 = 209667, B = 120768274, arrivals 108/92. -/
theorem cell5_arrivals :
    iter 108 120768274 = 1 ∧ iter 92 1086914465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120768274 ↔ P 1086914465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 120768274 = iter 107 1086914465 := by
  decide +kernel
/-- Cell 6 at j = 3276: u = 99 + 3276*128 = 419427, B = 241590034, arrivals 109/82. -/
theorem cell6_arrivals :
    iter 109 241590034 = 1 ∧ iter 82 2174310305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241590034 ↔ P 2174310305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 241590034 ≠ iter k 2174310305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3276: u = 35 + 3276*256 = 838691, B = 483086098, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 483086098 = 1 ∧ iter 110 4347774881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483086098 ↔ P 4347774881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48363158. -/
theorem cell7_meet : iter 16 483086098 = iter 16 4347774881 := by
  decide +kernel
/-- Cell 8 at j = 3276: u = 419 + 3276*512 = 1677731, B = 966373138, arrivals 271/187. -/
theorem cell8_arrivals :
    iter 271 966373138 = 1 ∧ iter 187 8697358241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966373138 ↔ P 8697358241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 270, value 2. -/
theorem cell8_meet : iter 270 966373138 = iter 270 8697358241 := by
  decide +kernel
/-- Cell 9 at j = 3276: u = 675 + 3276*1024 = 3355299, B = 1932652306, arrivals 112/161. -/
theorem cell9_arrivals :
    iter 112 1932652306 = 1 ∧ iter 161 17393870753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1932652306 ↔ P 17393870753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1932652306 ≠ iter k 17393870753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3276: u = 163 + 3276*2048 = 6709411, B = 3864620818, arrivals 143/151. -/
theorem cell10_arrivals :
    iter 143 3864620818 = 1 ∧ iter 151 34781587361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3864620818 ↔ P 34781587361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3864620818 = iter 150 34781587361 := by
  decide +kernel
/-- Cell 11 at j = 3276: u = 1187 + 3276*4096 = 13419683, B = 7729737490, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7729737490 = 1 ∧ iter 152 69567637409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7729737490 ↔ P 69567637409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 1973. -/
theorem cell11_meet : iter 117 7729737490 = iter 117 69567637409 := by
  decide +kernel
/-- Cell 12 at j = 3276: u = 7331 + 3276*8192 = 26844323, B = 15462330130, arrivals 191/153. -/
theorem cell12_arrivals :
    iter 191 15462330130 = 1 ∧ iter 153 139160971169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15462330130 ↔ P 139160971169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15462330130 = iter 190 139160971169 := by
  decide +kernel
/-- Cell 13 at j = 3276: u = 3235 + 3276*16384 = 53677219, B = 30918078226, arrivals 154/138. -/
theorem cell13_arrivals :
    iter 154 30918078226 = 1 ∧ iter 138 278262704033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30918078226 ↔ P 278262704033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30918078226 = iter 153 278262704033 := by
  decide +kernel
/-- Cell 14 at j = 3276: u = 11427 + 3276*32768 = 107359395, B = 61839011602, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 61839011602 = 1 ∧ iter 185 556551104417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61839011602 ↔ P 556551104417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 93073088. -/
theorem cell14_meet : iter 49 61839011602 = iter 49 556551104417 := by
  decide +kernel
/-- Cell 16 at j = 3276: u = 27811 + 3276*131072 = 429419683, B = 247345737490, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 247345737490 = 1 ∧ iter 168 2226111637409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247345737490 ↔ P 2226111637409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 309880793. -/
theorem cell16_meet : iter 35 247345737490 = iter 35 2226111637409 := by
  decide +kernel
/-- Cell 17 at j = 3276: u = 224419 + 3276*262144 = 859008163, B = 494788701970, arrivals 120/158. -/
theorem cell17_arrivals :
    iter 120 494788701970 = 1 ∧ iter 158 4453098317729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494788701970 ↔ P 4453098317729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 494788701970 = iter 157 4453098317729 := by
  decide +kernel
/-- Cell 18 at j = 3276: u = 93347 + 3276*524288 = 1717660835, B = 989372641042, arrivals 262/132. -/
theorem cell18_arrivals :
    iter 262 989372641042 = 1 ∧ iter 132 8904353769377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989372641042 ↔ P 8904353769377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 989372641042 = iter 261 8904353769377 := by
  decide +kernel
/-- Cell 28 at j = 3276: u = 409824419 + 3276*452984832 = 1484388134051, B = 855007565213458, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 855007565213458 = 1 ∧ iter 221 7695068086921121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855007565213458 ↔ P 7695068086921121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 5655149561. -/
theorem cell28_meet : iter 60 855007565213458 = iter 60 7695068086921121 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3276: [0, 2, 3, 6, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3774034 ≠ iter k 33966305 ∧
    iter k 15099922 ≠ iter k 135899297 ∧
    iter k 30198034 ≠ iter k 271782305 ∧
    iter k 241590034 ≠ iter k 2174310305 ∧
    iter k 1932652306 ≠ iter k 17393870753 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ3276
