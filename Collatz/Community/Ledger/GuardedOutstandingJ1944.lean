set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1944.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1944, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1944 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1944.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1944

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










/-- Cell 0 at j = 1944: u = 0 + 1944*2 = 3888, B = 2239570, arrivals 164/80. -/
theorem cell0_arrivals :
    iter 164 2239570 = 1 ∧ iter 80 20156129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2239570 ↔ P 20156129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 163, value 2. -/
theorem cell0_meet : iter 163 2239570 = iter 163 20156129 := by
  decide +kernel
/-- Cell 1 at j = 1944: u = 1 + 1944*4 = 7777, B = 4479634, arrivals 100/138. -/
theorem cell1_arrivals :
    iter 100 4479634 = 1 ∧ iter 138 40316705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4479634 ↔ P 40316705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4479634 = iter 137 40316705 := by
  decide +kernel
/-- Cell 2 at j = 1944: u = 7 + 1944*8 = 15559, B = 8962066, arrivals 82/101. -/
theorem cell2_arrivals :
    iter 82 8962066 = 1 ∧ iter 101 80658593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8962066 ↔ P 80658593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8962066 ≠ iter k 80658593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1944: u = 11 + 1944*16 = 31115, B = 17922322, arrivals 102/186. -/
theorem cell3_arrivals :
    iter 102 17922322 = 1 ∧ iter 186 161300897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17922322 ↔ P 161300897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 17922322 = iter 185 161300897 := by
  decide +kernel
/-- Cell 4 at j = 1944: u = 19 + 1944*32 = 62227, B = 35842834, arrivals 84/84. -/
theorem cell4_arrivals :
    iter 84 35842834 = 1 ∧ iter 84 322585505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35842834 ↔ P 322585505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 66, value 101. -/
theorem cell4_meet : iter 66 35842834 = iter 66 322585505 := by
  decide +kernel
/-- Cell 5 at j = 1944: u = 3 + 1944*64 = 124419, B = 71665426, arrivals 169/142. -/
theorem cell5_arrivals :
    iter 169 71665426 = 1 ∧ iter 142 644988833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71665426 ↔ P 644988833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71665426 ≠ iter k 644988833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1944: u = 99 + 1944*128 = 248931, B = 143384338, arrivals 189/165. -/
theorem cell6_arrivals :
    iter 189 143384338 = 1 ∧ iter 165 1290459041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143384338 ↔ P 1290459041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 143384338 = iter 188 1290459041 := by
  decide +kernel
/-- Cell 7 at j = 1944: u = 35 + 1944*256 = 497699, B = 286674706, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 286674706 = 1 ∧ iter 182 2580072353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286674706 ↔ P 2580072353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28699841. -/
theorem cell7_meet : iter 16 286674706 = iter 16 2580072353 := by
  decide +kernel
/-- Cell 8 at j = 1944: u = 419 + 1944*512 = 995747, B = 573550354, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 573550354 = 1 ∧ iter 107 5161953185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573550354 ↔ P 5161953185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 43064849. -/
theorem cell8_meet : iter 18 573550354 = iter 18 5161953185 := by
  decide +kernel
/-- Cell 9 at j = 1944: u = 675 + 1944*1024 = 1991331, B = 1147006738, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 1147006738 = 1 ∧ iter 168 10323060641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147006738 ↔ P 10323060641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 27249743. -/
theorem cell9_meet : iter 26 1147006738 = iter 26 10323060641 := by
  decide +kernel
/-- Cell 10 at j = 1944: u = 163 + 1944*2048 = 3981475, B = 2293329682, arrivals 109/155. -/
theorem cell10_arrivals :
    iter 109 2293329682 = 1 ∧ iter 155 20639967137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2293329682 ↔ P 20639967137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2293329682 = iter 154 20639967137 := by
  decide +kernel
/-- Cell 11 at j = 1944: u = 1187 + 1944*4096 = 7963811, B = 4587155218, arrivals 148/91. -/
theorem cell11_arrivals :
    iter 148 4587155218 = 1 ∧ iter 91 41284396961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4587155218 ↔ P 41284396961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4587155218 ≠ iter k 41284396961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1944: u = 7331 + 1944*8192 = 15932579, B = 9177165586, arrivals 130/195. -/
theorem cell12_arrivals :
    iter 130 9177165586 = 1 ∧ iter 195 82594490273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9177165586 ↔ P 82594490273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9177165586 ≠ iter k 82594490273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1944: u = 3235 + 1944*16384 = 31853731, B = 18347749138, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 18347749138 = 1 ∧ iter 169 165129742241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18347749138 ↔ P 165129742241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 518366. -/
theorem cell13_meet : iter 69 18347749138 = iter 69 165129742241 := by
  decide +kernel
/-- Cell 14 at j = 1944: u = 11427 + 1944*32768 = 63712419, B = 36698353426, arrivals 113/124. -/
theorem cell14_arrivals :
    iter 113 36698353426 = 1 ∧ iter 124 330285180833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36698353426 ↔ P 330285180833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36698353426 ≠ iter k 330285180833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1944: u = 27811 + 1944*131072 = 254831779, B = 146783104786, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 146783104786 = 1 ∧ iter 115 1321047943073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146783104786 ↔ P 1321047943073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 14546261. -/
theorem cell16_meet : iter 45 146783104786 = iter 45 1321047943073 := by
  decide +kernel
/-- Cell 17 at j = 1944: u = 224419 + 1944*262144 = 509832355, B = 293663436562, arrivals 154/154. -/
theorem cell17_arrivals :
    iter 154 293663436562 = 1 ∧ iter 154 2642970929057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293663436562 ↔ P 2642970929057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 58204313. -/
theorem cell17_meet : iter 44 293663436562 = iter 44 2642970929057 := by
  decide +kernel
/-- Cell 18 at j = 1944: u = 93347 + 1944*524288 = 1019309219, B = 587122110226, arrivals 117/177. -/
theorem cell18_arrivals :
    iter 117 587122110226 = 1 ∧ iter 177 5284098992033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587122110226 ↔ P 5284098992033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 587122110226 = iter 176 5284098992033 := by
  decide +kernel
/-- Cell 28 at j = 1944: u = 409824419 + 1944*452984832 = 881012337827, B = 507463106588434, arrivals 182/187. -/
theorem cell28_arrivals :
    iter 182 507463106588434 = 1 ∧ iter 187 4567167959295905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507463106588434 ↔ P 4567167959295905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 507463106588434 ≠ iter k 4567167959295905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1944: [2, 5, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8962066 ≠ iter k 80658593 ∧
    iter k 71665426 ≠ iter k 644988833 ∧
    iter k 4587155218 ≠ iter k 41284396961 ∧
    iter k 9177165586 ≠ iter k 82594490273 ∧
    iter k 36698353426 ≠ iter k 330285180833 ∧
    iter k 507463106588434 ≠ iter k 4567167959295905 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1944
