set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1392.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1392, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1392 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1392.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1392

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










/-- Cell 0 at j = 1392: u = 0 + 1392*2 = 2784, B = 1603666, arrivals 51/154. -/
theorem cell0_arrivals :
    iter 51 1603666 = 1 ∧ iter 154 14432993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1603666 ↔ P 14432993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1603666 ≠ iter k 14432993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1392: u = 1 + 1392*4 = 5569, B = 3207826, arrivals 55/98. -/
theorem cell1_arrivals :
    iter 55 3207826 = 1 ∧ iter 98 28870433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3207826 ↔ P 28870433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3207826 ≠ iter k 28870433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1392: u = 7 + 1392*8 = 11143, B = 6418450, arrivals 67/118. -/
theorem cell2_arrivals :
    iter 67 6418450 = 1 ∧ iter 118 57766049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6418450 ↔ P 57766049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6418450 ≠ iter k 57766049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1392: u = 11 + 1392*16 = 22283, B = 12835090, arrivals 203/122. -/
theorem cell3_arrivals :
    iter 203 12835090 = 1 ∧ iter 122 115515809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12835090 ↔ P 115515809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12835090 ≠ iter k 115515809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1392: u = 19 + 1392*32 = 44563, B = 25668370, arrivals 85/166. -/
theorem cell4_arrivals :
    iter 85 25668370 = 1 ∧ iter 166 231015329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25668370 ↔ P 231015329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25668370 ≠ iter k 231015329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1392: u = 3 + 1392*64 = 89091, B = 51316498, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 51316498 = 1 ∧ iter 121 461848481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51316498 ↔ P 461848481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 6502079. -/
theorem cell5_meet : iter 22 51316498 = iter 22 461848481 := by
  decide +kernel
/-- Cell 6 at j = 1392: u = 99 + 1392*128 = 178275, B = 102686482, arrivals 122/206. -/
theorem cell6_arrivals :
    iter 122 102686482 = 1 ∧ iter 206 924178337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102686482 ↔ P 924178337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 205, value 2. -/
theorem cell6_meet : iter 205 102686482 = iter 205 924178337 := by
  decide +kernel
/-- Cell 7 at j = 1392: u = 35 + 1392*256 = 356387, B = 205278994, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 205278994 = 1 ∧ iter 123 1847510945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205278994 ↔ P 1847510945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20551079. -/
theorem cell7_meet : iter 16 205278994 = iter 16 1847510945 := by
  decide +kernel
/-- Cell 8 at j = 1392: u = 419 + 1392*512 = 713123, B = 410758930, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 410758930 = 1 ∧ iter 73 3696830369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410758930 ↔ P 3696830369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 30841706. -/
theorem cell8_meet : iter 18 410758930 = iter 18 3696830369 := by
  decide +kernel
/-- Cell 9 at j = 1392: u = 675 + 1392*1024 = 1426083, B = 821423890, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 821423890 = 1 ∧ iter 163 7392815009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821423890 ↔ P 7392815009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 776. -/
theorem cell9_meet : iter 85 821423890 = iter 85 7392815009 := by
  decide +kernel
/-- Cell 10 at j = 1392: u = 163 + 1392*2048 = 2850979, B = 1642163986, arrivals 126/175. -/
theorem cell10_arrivals :
    iter 126 1642163986 = 1 ∧ iter 175 14779475873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1642163986 ↔ P 14779475873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1642163986 ≠ iter k 14779475873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1392: u = 1187 + 1392*4096 = 5702819, B = 3284823826, arrivals 108/127. -/
theorem cell11_arrivals :
    iter 108 3284823826 = 1 ∧ iter 127 29563414433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3284823826 ↔ P 29563414433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3284823826 ≠ iter k 29563414433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1392: u = 7331 + 1392*8192 = 11410595, B = 6572502802, arrivals 128/166. -/
theorem cell12_arrivals :
    iter 128 6572502802 = 1 ∧ iter 166 59152525217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6572502802 ↔ P 59152525217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6572502802 = iter 165 59152525217 := by
  decide +kernel
/-- Cell 13 at j = 1392: u = 3235 + 1392*16384 = 22809763, B = 13138423570, arrivals 194/194. -/
theorem cell13_arrivals :
    iter 194 13138423570 = 1 ∧ iter 194 118245812129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13138423570 ↔ P 118245812129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 37540595. -/
theorem cell13_meet : iter 56 13138423570 = iter 56 118245812129 := by
  decide +kernel
/-- Cell 14 at j = 1392: u = 11427 + 1392*32768 = 45624483, B = 26279702290, arrivals 252/114. -/
theorem cell14_arrivals :
    iter 252 26279702290 = 1 ∧ iter 114 236517320609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26279702290 ↔ P 236517320609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 251, value 2. -/
theorem cell14_meet : iter 251 26279702290 = iter 251 236517320609 := by
  decide +kernel
/-- Cell 16 at j = 1392: u = 27811 + 1392*131072 = 182480035, B = 105108500242, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 105108500242 = 1 ∧ iter 208 945976502177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105108500242 ↔ P 945976502177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 16684886. -/
theorem cell16_meet : iter 57 105108500242 = iter 57 945976502177 := by
  decide +kernel
/-- Cell 17 at j = 1392: u = 224419 + 1392*262144 = 365128867, B = 210314227474, arrivals 171/133. -/
theorem cell17_arrivals :
    iter 171 210314227474 = 1 ∧ iter 133 1892828047265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210314227474 ↔ P 1892828047265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 210314227474 = iter 170 1892828047265 := by
  decide +kernel
/-- Cell 18 at j = 1392: u = 93347 + 1392*524288 = 729902243, B = 420423692050, arrivals 172/137. -/
theorem cell18_arrivals :
    iter 172 420423692050 = 1 ∧ iter 137 3783813228449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420423692050 ↔ P 3783813228449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 420423692050 ≠ iter k 3783813228449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1392: u = 409824419 + 1392*452984832 = 630964710563, B = 363435673284370, arrivals 269/261. -/
theorem cell28_arrivals :
    iter 269 363435673284370 = 1 ∧ iter 261 3270921059559329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363435673284370 ↔ P 3270921059559329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 268, value 2. -/
theorem cell28_meet : iter 268 363435673284370 = iter 268 3270921059559329 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1392: [0, 1, 2, 3, 4, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1603666 ≠ iter k 14432993 ∧
    iter k 3207826 ≠ iter k 28870433 ∧
    iter k 6418450 ≠ iter k 57766049 ∧
    iter k 12835090 ≠ iter k 115515809 ∧
    iter k 25668370 ≠ iter k 231015329 ∧
    iter k 1642163986 ≠ iter k 14779475873 ∧
    iter k 3284823826 ≠ iter k 29563414433 ∧
    iter k 420423692050 ≠ iter k 3783813228449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1392
