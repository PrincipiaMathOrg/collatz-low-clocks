set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3394.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3394, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3394 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3394.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3394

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










/-- Cell 0 at j = 3394: u = 0 + 3394*2 = 6788, B = 3909970, arrivals 160/160. -/
theorem cell0_arrivals :
    iter 160 3909970 = 1 ∧ iter 160 35189729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3909970 ↔ P 35189729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 418007. -/
theorem cell0_meet : iter 27 3909970 = iter 27 35189729 := by
  decide +kernel
/-- Cell 1 at j = 3394: u = 1 + 3394*4 = 13577, B = 7820434, arrivals 131/161. -/
theorem cell1_arrivals :
    iter 131 7820434 = 1 ∧ iter 161 70383905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7820434 ↔ P 70383905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7820434 = iter 160 70383905 := by
  decide +kernel
/-- Cell 2 at j = 3394: u = 7 + 3394*8 = 27159, B = 15643666, arrivals 70/70. -/
theorem cell2_arrivals :
    iter 70 15643666 = 1 ∧ iter 70 140792993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15643666 ↔ P 140792993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 49610. -/
theorem cell2_meet : iter 40 15643666 = iter 40 140792993 := by
  decide +kernel
/-- Cell 3 at j = 3394: u = 11 + 3394*16 = 54315, B = 31285522, arrivals 152/163. -/
theorem cell3_arrivals :
    iter 152 31285522 = 1 ∧ iter 163 281569697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31285522 ↔ P 281569697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31285522 ≠ iter k 281569697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3394: u = 19 + 3394*32 = 108627, B = 62569234, arrivals 107/210. -/
theorem cell4_arrivals :
    iter 107 62569234 = 1 ∧ iter 210 563123105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62569234 ↔ P 563123105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62569234 ≠ iter k 563123105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3394: u = 3 + 3394*64 = 217219, B = 125118226, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 125118226 = 1 ∧ iter 165 1126064033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125118226 ↔ P 1126064033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 20064152. -/
theorem cell5_meet : iter 28 125118226 = iter 28 1126064033 := by
  decide +kernel
/-- Cell 6 at j = 3394: u = 99 + 3394*128 = 434531, B = 250289938, arrivals 231/139. -/
theorem cell6_arrivals :
    iter 231 250289938 = 1 ∧ iter 139 2252609441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250289938 ↔ P 2252609441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 230, value 2. -/
theorem cell6_meet : iter 230 250289938 = iter 230 2252609441 := by
  decide +kernel
/-- Cell 7 at j = 3394: u = 35 + 3394*256 = 868899, B = 500485906, arrivals 194/129. -/
theorem cell7_arrivals :
    iter 194 500485906 = 1 ∧ iter 129 4504373153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500485906 ↔ P 4504373153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 500485906 ≠ iter k 4504373153 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3394: u = 419 + 3394*512 = 1738147, B = 1001172754, arrivals 176/195. -/
theorem cell8_arrivals :
    iter 176 1001172754 = 1 ∧ iter 195 9010554785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001172754 ↔ P 9010554785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1001172754 ≠ iter k 9010554785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3394: u = 675 + 3394*1024 = 3476131, B = 2002251538, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2002251538 = 1 ∧ iter 139 18020263841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2002251538 ↔ P 18020263841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 15050819. -/
theorem cell9_meet : iter 34 2002251538 = iter 34 18020263841 := by
  decide +kernel
/-- Cell 10 at j = 3394: u = 163 + 3394*2048 = 6951075, B = 4003819282, arrivals 170/151. -/
theorem cell10_arrivals :
    iter 170 4003819282 = 1 ∧ iter 151 36034373537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4003819282 ↔ P 36034373537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4003819282 ≠ iter k 36034373537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3394: u = 1187 + 3394*4096 = 13903011, B = 8008134418, arrivals 141/217. -/
theorem cell11_arrivals :
    iter 141 8008134418 = 1 ∧ iter 217 72073209761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8008134418 ↔ P 72073209761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 8008134418 = iter 216 72073209761 := by
  decide +kernel
/-- Cell 12 at j = 3394: u = 7331 + 3394*8192 = 27810979, B = 16019123986, arrivals 115/115. -/
theorem cell12_arrivals :
    iter 115 16019123986 = 1 ∧ iter 115 144172115873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16019123986 ↔ P 144172115873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 85, value 15104. -/
theorem cell12_meet : iter 85 16019123986 = iter 85 144172115873 := by
  decide +kernel
/-- Cell 13 at j = 3394: u = 3235 + 3394*16384 = 55610531, B = 32031665938, arrivals 143/154. -/
theorem cell13_arrivals :
    iter 143 32031665938 = 1 ∧ iter 154 288284993441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32031665938 ↔ P 288284993441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32031665938 ≠ iter k 288284993441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3394: u = 11427 + 3394*32768 = 111226019, B = 64066187026, arrivals 144/174. -/
theorem cell14_arrivals :
    iter 144 64066187026 = 1 ∧ iter 174 576595683233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64066187026 ↔ P 576595683233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 64066187026 = iter 173 576595683233 := by
  decide +kernel
/-- Cell 16 at j = 3394: u = 27811 + 3394*131072 = 444886179, B = 256254439186, arrivals 157/176. -/
theorem cell16_arrivals :
    iter 157 256254439186 = 1 ∧ iter 176 2306289952673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256254439186 ↔ P 2306289952673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 256254439186 ≠ iter k 2306289952673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3394: u = 224419 + 3394*262144 = 889941155, B = 512606105362, arrivals 150/166. -/
theorem cell17_arrivals :
    iter 150 512606105362 = 1 ∧ iter 166 4613454948257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512606105362 ↔ P 4613454948257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 512606105362 = iter 165 4613454948257 := by
  decide +kernel
/-- Cell 18 at j = 3394: u = 93347 + 3394*524288 = 1779526819, B = 1025007447826, arrivals 251/148. -/
theorem cell18_arrivals :
    iter 251 1025007447826 = 1 ∧ iter 148 9225067030433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025007447826 ↔ P 9225067030433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1025007447826 ≠ iter k 9225067030433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3394: u = 409824419 + 3394*452984832 = 1537840344227, B = 885796038274834, arrivals 210/172. -/
theorem cell28_arrivals :
    iter 210 885796038274834 = 1 ∧ iter 172 7972164344473505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885796038274834 ↔ P 7972164344473505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 885796038274834 = iter 209 7972164344473505 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3394: [3, 4, 7, 8, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31285522 ≠ iter k 281569697 ∧
    iter k 62569234 ≠ iter k 563123105 ∧
    iter k 500485906 ≠ iter k 4504373153 ∧
    iter k 1001172754 ≠ iter k 9010554785 ∧
    iter k 4003819282 ≠ iter k 36034373537 ∧
    iter k 32031665938 ≠ iter k 288284993441 ∧
    iter k 256254439186 ≠ iter k 2306289952673 ∧
    iter k 1025007447826 ≠ iter k 9225067030433 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3394
