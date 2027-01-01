set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 221.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 221, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 221 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 221.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ221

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










/-- Cell 0 at j = 221: u = 0 + 221*2 = 442, B = 254674, arrivals 99/145. -/
theorem cell0_arrivals :
    iter 99 254674 = 1 ∧ iter 145 2292065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254674 ↔ P 2292065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 254674 = iter 144 2292065 := by
  decide +kernel
/-- Cell 1 at j = 221: u = 1 + 221*4 = 885, B = 509842, arrivals 70/146. -/
theorem cell1_arrivals :
    iter 70 509842 = 1 ∧ iter 146 4588577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509842 ↔ P 4588577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 509842 = iter 145 4588577 := by
  decide +kernel
/-- Cell 2 at j = 221: u = 7 + 221*8 = 1775, B = 1022482, arrivals 71/101. -/
theorem cell2_arrivals :
    iter 71 1022482 = 1 ∧ iter 101 9202337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022482 ↔ P 9202337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 1022482 = iter 100 9202337 := by
  decide +kernel
/-- Cell 3 at j = 221: u = 11 + 221*16 = 3547, B = 2043154, arrivals 186/72. -/
theorem cell3_arrivals :
    iter 186 2043154 = 1 ∧ iter 72 18388385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2043154 ↔ P 18388385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 2043154 = iter 185 18388385 := by
  decide +kernel
/-- Cell 4 at j = 221: u = 19 + 221*32 = 7091, B = 4084498, arrivals 149/130. -/
theorem cell4_arrivals :
    iter 149 4084498 = 1 ∧ iter 130 36760481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4084498 ↔ P 36760481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4084498 ≠ iter k 36760481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 221: u = 3 + 221*64 = 14147, B = 8148754, arrivals 215/93. -/
theorem cell5_arrivals :
    iter 215 8148754 = 1 ∧ iter 93 73338785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8148754 ↔ P 73338785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 214, value 2. -/
theorem cell5_meet : iter 214 8148754 = iter 214 73338785 := by
  decide +kernel
/-- Cell 6 at j = 221: u = 99 + 221*128 = 28387, B = 16350994, arrivals 151/281. -/
theorem cell6_arrivals :
    iter 151 16350994 = 1 ∧ iter 281 147158945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16350994 ↔ P 147158945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 280, value 2. -/
theorem cell6_meet : iter 280 16350994 = iter 280 147158945 := by
  decide +kernel
/-- Cell 7 at j = 221: u = 35 + 221*256 = 56611, B = 32608018, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 32608018 = 1 ∧ iter 152 293472161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32608018 ↔ P 293472161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 86, value 47. -/
theorem cell7_meet : iter 86 32608018 = iter 86 293472161 := by
  decide +kernel
/-- Cell 8 at j = 221: u = 419 + 221*512 = 113571, B = 65416978, arrivals 107/199. -/
theorem cell8_arrivals :
    iter 107 65416978 = 1 ∧ iter 199 588752801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65416978 ↔ P 588752801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 198, value 2. -/
theorem cell8_meet : iter 198 65416978 = iter 198 588752801 := by
  decide +kernel
/-- Cell 9 at j = 221: u = 675 + 221*1024 = 226979, B = 130739986, arrivals 146/81. -/
theorem cell9_arrivals :
    iter 146 130739986 = 1 ∧ iter 81 1176659873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130739986 ↔ P 1176659873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 130739986 ≠ iter k 1176659873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 221: u = 163 + 221*2048 = 452771, B = 260796178, arrivals 136/98. -/
theorem cell10_arrivals :
    iter 136 260796178 = 1 ∧ iter 98 2347165601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260796178 ↔ P 2347165601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 260796178 = iter 135 2347165601 := by
  decide +kernel
/-- Cell 11 at j = 221: u = 1187 + 221*4096 = 906403, B = 522088210, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 522088210 = 1 ∧ iter 137 4698793889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522088210 ↔ P 4698793889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 4966958. -/
theorem cell11_meet : iter 40 522088210 = iter 40 4698793889 := by
  decide +kernel
/-- Cell 12 at j = 221: u = 7331 + 221*8192 = 1817763, B = 1047031570, arrivals 111/100. -/
theorem cell12_arrivals :
    iter 111 1047031570 = 1 ∧ iter 100 9423284129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047031570 ↔ P 9423284129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1047031570 ≠ iter k 9423284129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 221: u = 3235 + 221*16384 = 3624099, B = 2087481106, arrivals 158/104. -/
theorem cell13_arrivals :
    iter 158 2087481106 = 1 ∧ iter 104 18787329953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2087481106 ↔ P 18787329953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 2087481106 = iter 157 18787329953 := by
  decide +kernel
/-- Cell 14 at j = 221: u = 11427 + 221*32768 = 7253155, B = 4177817362, arrivals 243/140. -/
theorem cell14_arrivals :
    iter 243 4177817362 = 1 ∧ iter 140 37600356257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4177817362 ↔ P 37600356257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4177817362 ≠ iter k 37600356257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 221: u = 27811 + 221*131072 = 28994723, B = 16700960530, arrivals 72/180. -/
theorem cell16_arrivals :
    iter 72 16700960530 = 1 ∧ iter 180 150308644769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16700960530 ↔ P 150308644769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 16700960530 = iter 179 150308644769 := by
  decide +kernel
/-- Cell 17 at j = 221: u = 224419 + 221*262144 = 58158243, B = 33499148050, arrivals 78/162. -/
theorem cell17_arrivals :
    iter 78 33499148050 = 1 ∧ iter 162 301492332449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33499148050 ↔ P 301492332449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 33499148050 = iter 161 301492332449 := by
  decide +kernel
/-- Cell 18 at j = 221: u = 93347 + 221*524288 = 115960995, B = 66793533202, arrivals 106/171. -/
theorem cell18_arrivals :
    iter 106 66793533202 = 1 ∧ iter 171 601141798817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66793533202 ↔ P 601141798817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 66793533202 ≠ iter k 601141798817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 221: u = 409824419 + 221*452984832 = 100519472291, B = 57899216039698, arrivals 160/149. -/
theorem cell28_arrivals :
    iter 160 57899216039698 = 1 ∧ iter 149 521092944357281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57899216039698 ↔ P 521092944357281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 57899216039698 ≠ iter k 521092944357281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 221: [4, 9, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4084498 ≠ iter k 36760481 ∧
    iter k 130739986 ≠ iter k 1176659873 ∧
    iter k 1047031570 ≠ iter k 9423284129 ∧
    iter k 4177817362 ≠ iter k 37600356257 ∧
    iter k 66793533202 ≠ iter k 601141798817 ∧
    iter k 57899216039698 ≠ iter k 521092944357281 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ221
