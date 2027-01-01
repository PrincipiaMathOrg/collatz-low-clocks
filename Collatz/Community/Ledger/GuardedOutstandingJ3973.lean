set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3973.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3973, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3973 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3973.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3973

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










/-- Cell 0 at j = 3973: u = 0 + 3973*2 = 7946, B = 4576978, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4576978 = 1 ∧ iter 81 41192801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4576978 ↔ P 41192801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 9677. -/
theorem cell0_meet : iter 39 4576978 = iter 39 41192801 := by
  decide +kernel
/-- Cell 1 at j = 3973: u = 1 + 3973*4 = 15893, B = 9154450, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 9154450 = 1 ∧ iter 128 82390049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9154450 ↔ P 82390049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 38. -/
theorem cell1_meet : iter 113 9154450 = iter 113 82390049 := by
  decide +kernel
/-- Cell 2 at j = 3973: u = 7 + 3973*8 = 31791, B = 18311698, arrivals 148/159. -/
theorem cell2_arrivals :
    iter 148 18311698 = 1 ∧ iter 159 164805281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18311698 ↔ P 164805281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18311698 ≠ iter k 164805281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3973: u = 11 + 3973*16 = 63579, B = 36621586, arrivals 92/141. -/
theorem cell3_arrivals :
    iter 92 36621586 = 1 ∧ iter 141 329594273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36621586 ↔ P 329594273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36621586 ≠ iter k 329594273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3973: u = 19 + 3973*32 = 127155, B = 73241362, arrivals 215/158. -/
theorem cell4_arrivals :
    iter 215 73241362 = 1 ∧ iter 158 659172257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73241362 ↔ P 659172257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73241362 ≠ iter k 659172257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3973: u = 3 + 3973*64 = 254275, B = 146462482, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 146462482 = 1 ∧ iter 162 1318162337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146462482 ↔ P 1318162337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 3527021. -/
theorem cell5_meet : iter 45 146462482 = iter 45 1318162337 := by
  decide +kernel
/-- Cell 6 at j = 3973: u = 99 + 3973*128 = 508643, B = 292978450, arrivals 133/125. -/
theorem cell6_arrivals :
    iter 133 292978450 = 1 ∧ iter 125 2636806049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292978450 ↔ P 2636806049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 292978450 = iter 132 2636806049 := by
  decide +kernel
/-- Cell 7 at j = 3973: u = 35 + 3973*256 = 1017123, B = 585862930, arrivals 172/134. -/
theorem cell7_arrivals :
    iter 172 585862930 = 1 ∧ iter 134 5272766369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585862930 ↔ P 5272766369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 585862930 = iter 171 5272766369 := by
  decide +kernel
/-- Cell 8 at j = 3973: u = 419 + 3973*512 = 2034595, B = 1171926802, arrivals 181/165. -/
theorem cell8_arrivals :
    iter 181 1171926802 = 1 ∧ iter 165 10547341217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171926802 ↔ P 10547341217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1171926802 = iter 180 10547341217 := by
  decide +kernel
/-- Cell 9 at j = 3973: u = 675 + 3973*1024 = 4069027, B = 2343759634, arrivals 128/163. -/
theorem cell9_arrivals :
    iter 128 2343759634 = 1 ∧ iter 163 21093836705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2343759634 ↔ P 21093836705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2343759634 ≠ iter k 21093836705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3973: u = 163 + 3973*2048 = 8136867, B = 4686835474, arrivals 91/137. -/
theorem cell10_arrivals :
    iter 91 4686835474 = 1 ∧ iter 137 42181519265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4686835474 ↔ P 42181519265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 4686835474 = iter 136 42181519265 := by
  decide +kernel
/-- Cell 11 at j = 3973: u = 1187 + 3973*4096 = 16274595, B = 9374166802, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9374166802 = 1 ∧ iter 176 84367501217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9374166802 ↔ P 84367501217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 156944. -/
theorem cell11_meet : iter 65 9374166802 = iter 65 84367501217 := by
  decide +kernel
/-- Cell 12 at j = 3973: u = 7331 + 3973*8192 = 32554147, B = 18751188754, arrivals 242/223. -/
theorem cell12_arrivals :
    iter 242 18751188754 = 1 ∧ iter 223 168760698785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18751188754 ↔ P 168760698785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18751188754 ≠ iter k 168760698785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3973: u = 3235 + 3973*16384 = 65096867, B = 37495795474, arrivals 170/140. -/
theorem cell13_arrivals :
    iter 170 37495795474 = 1 ∧ iter 140 337462159265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37495795474 ↔ P 337462159265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 37495795474 = iter 169 337462159265 := by
  decide +kernel
/-- Cell 14 at j = 3973: u = 11427 + 3973*32768 = 130198691, B = 74994446098, arrivals 179/198. -/
theorem cell14_arrivals :
    iter 179 74994446098 = 1 ∧ iter 198 674950014881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74994446098 ↔ P 674950014881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74994446098 ≠ iter k 674950014881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3973: u = 27811 + 3973*131072 = 520776867, B = 299967475474, arrivals 265/181. -/
theorem cell16_arrivals :
    iter 265 299967475474 = 1 ∧ iter 181 2699707279265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299967475474 ↔ P 2699707279265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 264, value 2. -/
theorem cell16_meet : iter 264 299967475474 = iter 264 2699707279265 := by
  decide +kernel
/-- Cell 17 at j = 3973: u = 224419 + 3973*262144 = 1041722531, B = 600032177938, arrivals 155/171. -/
theorem cell17_arrivals :
    iter 155 600032177938 = 1 ∧ iter 171 5400289601441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600032177938 ↔ P 5400289601441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 600032177938 = iter 170 5400289601441 := by
  decide +kernel
/-- Cell 18 at j = 3973: u = 93347 + 3973*524288 = 2083089571, B = 1199859592978, arrivals 145/183. -/
theorem cell18_arrivals :
    iter 145 1199859592978 = 1 ∧ iter 183 10798736336801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199859592978 ↔ P 10798736336801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1199859592978 = iter 182 10798736336801 := by
  decide +kernel
/-- Cell 28 at j = 3973: u = 409824419 + 3973*452984832 = 1800118561955, B = 1036868291686162, arrivals 188/177. -/
theorem cell28_arrivals :
    iter 188 1036868291686162 = 1 ∧ iter 177 9331814625175457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036868291686162 ↔ P 9331814625175457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1036868291686162 ≠ iter k 9331814625175457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3973: [2, 3, 4, 9, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18311698 ≠ iter k 164805281 ∧
    iter k 36621586 ≠ iter k 329594273 ∧
    iter k 73241362 ≠ iter k 659172257 ∧
    iter k 2343759634 ≠ iter k 21093836705 ∧
    iter k 18751188754 ≠ iter k 168760698785 ∧
    iter k 74994446098 ≠ iter k 674950014881 ∧
    iter k 1036868291686162 ≠ iter k 9331814625175457 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3973
