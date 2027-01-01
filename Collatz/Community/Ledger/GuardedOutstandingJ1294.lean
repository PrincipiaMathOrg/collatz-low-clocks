set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1294.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1294, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1294 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1294.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1294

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










/-- Cell 0 at j = 1294: u = 0 + 1294*2 = 2588, B = 1490770, arrivals 81/146. -/
theorem cell0_arrivals :
    iter 81 1490770 = 1 ∧ iter 146 13416929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1490770 ↔ P 13416929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1490770 ≠ iter k 13416929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1294: u = 1 + 1294*4 = 5177, B = 2982034, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 2982034 = 1 ∧ iter 82 26838305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2982034 ↔ P 26838305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 49, value 13466. -/
theorem cell1_meet : iter 49 2982034 = iter 49 26838305 := by
  decide +kernel
/-- Cell 2 at j = 1294: u = 7 + 1294*8 = 10359, B = 5966866, arrivals 121/224. -/
theorem cell2_arrivals :
    iter 121 5966866 = 1 ∧ iter 224 53701793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5966866 ↔ P 53701793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5966866 ≠ iter k 53701793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1294: u = 11 + 1294*16 = 20715, B = 11931922, arrivals 149/111. -/
theorem cell3_arrivals :
    iter 149 11931922 = 1 ∧ iter 111 107387297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11931922 ↔ P 107387297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 11931922 = iter 148 107387297 := by
  decide +kernel
/-- Cell 4 at j = 1294: u = 19 + 1294*32 = 41427, B = 23862034, arrivals 85/188. -/
theorem cell4_arrivals :
    iter 85 23862034 = 1 ∧ iter 188 214758305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23862034 ↔ P 214758305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23862034 ≠ iter k 214758305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1294: u = 3 + 1294*64 = 82819, B = 47703826, arrivals 124/162. -/
theorem cell5_arrivals :
    iter 124 47703826 = 1 ∧ iter 162 429334433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47703826 ↔ P 429334433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 47703826 = iter 161 429334433 := by
  decide +kernel
/-- Cell 6 at j = 1294: u = 99 + 1294*128 = 165731, B = 95461138, arrivals 201/190. -/
theorem cell6_arrivals :
    iter 201 95461138 = 1 ∧ iter 190 859150241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95461138 ↔ P 859150241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 95461138 ≠ iter k 859150241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1294: u = 35 + 1294*256 = 331299, B = 190828306, arrivals 91/191. -/
theorem cell7_arrivals :
    iter 91 190828306 = 1 ∧ iter 191 1717454753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190828306 ↔ P 1717454753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 190828306 = iter 190 1717454753 := by
  decide +kernel
/-- Cell 8 at j = 1294: u = 419 + 1294*512 = 662947, B = 381857554, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 381857554 = 1 ∧ iter 119 3436717985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381857554 ↔ P 3436717985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 43007483. -/
theorem cell8_meet : iter 19 381857554 = iter 19 3436717985 := by
  decide +kernel
/-- Cell 9 at j = 1294: u = 675 + 1294*1024 = 1325731, B = 763621138, arrivals 193/239. -/
theorem cell9_arrivals :
    iter 193 763621138 = 1 ∧ iter 239 6872590241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763621138 ↔ P 6872590241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 238, value 2. -/
theorem cell9_meet : iter 238 763621138 = iter 238 6872590241 := by
  decide +kernel
/-- Cell 10 at j = 1294: u = 163 + 1294*2048 = 2650275, B = 1526558482, arrivals 148/232. -/
theorem cell10_arrivals :
    iter 148 1526558482 = 1 ∧ iter 232 13739026337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1526558482 ↔ P 13739026337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 1526558482 = iter 231 13739026337 := by
  decide +kernel
/-- Cell 11 at j = 1294: u = 1187 + 1294*4096 = 5301411, B = 3053612818, arrivals 119/157. -/
theorem cell11_arrivals :
    iter 119 3053612818 = 1 ∧ iter 157 27482515361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3053612818 ↔ P 27482515361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 3053612818 = iter 156 27482515361 := by
  decide +kernel
/-- Cell 12 at j = 1294: u = 7331 + 1294*8192 = 10607779, B = 6110080786, arrivals 131/177. -/
theorem cell12_arrivals :
    iter 131 6110080786 = 1 ∧ iter 177 54990727073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6110080786 ↔ P 54990727073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6110080786 = iter 176 54990727073 := by
  decide +kernel
/-- Cell 13 at j = 1294: u = 3235 + 1294*16384 = 21204131, B = 12213579538, arrivals 143/159. -/
theorem cell13_arrivals :
    iter 143 12213579538 = 1 ∧ iter 159 109922215841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12213579538 ↔ P 109922215841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 12213579538 = iter 158 109922215841 := by
  decide +kernel
/-- Cell 14 at j = 1294: u = 11427 + 1294*32768 = 42413219, B = 24430014226, arrivals 122/160. -/
theorem cell14_arrivals :
    iter 122 24430014226 = 1 ∧ iter 160 219870128033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24430014226 ↔ P 219870128033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 24430014226 = iter 159 219870128033 := by
  decide +kernel
/-- Cell 16 at j = 1294: u = 27811 + 1294*131072 = 169634979, B = 97709747986, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 97709747986 = 1 ∧ iter 154 879387731873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97709747986 ↔ P 879387731873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 11632808. -/
theorem cell16_meet : iter 59 97709747986 = iter 59 879387731873 := by
  decide +kernel
/-- Cell 17 at j = 1294: u = 224419 + 1294*262144 = 339438755, B = 195516722962, arrivals 239/266. -/
theorem cell17_arrivals :
    iter 239 195516722962 = 1 ∧ iter 266 1759650506657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195516722962 ↔ P 1759650506657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 195516722962 ≠ iter k 1759650506657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1294: u = 93347 + 1294*524288 = 678522019, B = 390828683026, arrivals 164/175. -/
theorem cell18_arrivals :
    iter 164 390828683026 = 1 ∧ iter 175 3517458147233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390828683026 ↔ P 3517458147233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 390828683026 ≠ iter k 3517458147233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1294: u = 409824419 + 1294*452984832 = 586572197027, B = 337865585487634, arrivals 272/207. -/
theorem cell28_arrivals :
    iter 272 337865585487634 = 1 ∧ iter 207 3040790269388705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337865585487634 ↔ P 3040790269388705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 337865585487634 ≠ iter k 3040790269388705 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1294: [0, 2, 4, 6, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1490770 ≠ iter k 13416929 ∧
    iter k 5966866 ≠ iter k 53701793 ∧
    iter k 23862034 ≠ iter k 214758305 ∧
    iter k 95461138 ≠ iter k 859150241 ∧
    iter k 195516722962 ≠ iter k 1759650506657 ∧
    iter k 390828683026 ≠ iter k 3517458147233 ∧
    iter k 337865585487634 ≠ iter k 3040790269388705 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1294
