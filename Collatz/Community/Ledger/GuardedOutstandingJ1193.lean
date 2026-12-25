set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1193.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1193, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1193 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1193.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1193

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










/-- Cell 0 at j = 1193: u = 0 + 1193*2 = 2386, B = 1374418, arrivals 73/111. -/
theorem cell0_arrivals :
    iter 73 1374418 = 1 ∧ iter 111 12369761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1374418 ↔ P 12369761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1374418 = iter 110 12369761 := by
  decide +kernel
/-- Cell 1 at j = 1193: u = 1 + 1193*4 = 4773, B = 2749330, arrivals 150/234. -/
theorem cell1_arrivals :
    iter 150 2749330 = 1 ∧ iter 234 24743969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2749330 ↔ P 24743969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 233, value 2. -/
theorem cell1_meet : iter 233 2749330 = iter 233 24743969 := by
  decide +kernel
/-- Cell 2 at j = 1193: u = 7 + 1193*8 = 9551, B = 5501458, arrivals 67/159. -/
theorem cell2_arrivals :
    iter 67 5501458 = 1 ∧ iter 159 49513121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5501458 ↔ P 49513121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 5501458 = iter 158 49513121 := by
  decide +kernel
/-- Cell 3 at j = 1193: u = 11 + 1193*16 = 19099, B = 11001106, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 11001106 = 1 ∧ iter 133 99009953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11001106 ↔ P 99009953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 220520. -/
theorem cell3_meet : iter 31 11001106 = iter 31 99009953 := by
  decide +kernel
/-- Cell 4 at j = 1193: u = 19 + 1193*32 = 38195, B = 22000402, arrivals 172/134. -/
theorem cell4_arrivals :
    iter 172 22000402 = 1 ∧ iter 134 198003617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22000402 ↔ P 198003617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 22000402 = iter 171 198003617 := by
  decide +kernel
/-- Cell 5 at j = 1193: u = 3 + 1193*64 = 76355, B = 43980562, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 43980562 = 1 ∧ iter 146 395825057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43980562 ↔ P 395825057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 13389284. -/
theorem cell5_meet : iter 35 43980562 = iter 35 395825057 := by
  decide +kernel
/-- Cell 6 at j = 1193: u = 99 + 1193*128 = 152803, B = 88014610, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 88014610 = 1 ∧ iter 155 792131489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88014610 ↔ P 792131489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 22303856. -/
theorem cell6_meet : iter 21 88014610 = iter 21 792131489 := by
  decide +kernel
/-- Cell 7 at j = 1193: u = 35 + 1193*256 = 305443, B = 175935250, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 175935250 = 1 ∧ iter 202 1583417249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175935250 ↔ P 1583417249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 26420087. -/
theorem cell7_meet : iter 17 175935250 = iter 17 1583417249 := by
  decide +kernel
/-- Cell 8 at j = 1193: u = 419 + 1193*512 = 611235, B = 352071442, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 352071442 = 1 ∧ iter 146 3168642977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352071442 ↔ P 3168642977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 19826381. -/
theorem cell8_meet : iter 20 352071442 = iter 20 3168642977 := by
  decide +kernel
/-- Cell 9 at j = 1193: u = 675 + 1193*1024 = 1222307, B = 704048914, arrivals 82/82. -/
theorem cell9_arrivals :
    iter 82 704048914 = 1 ∧ iter 82 6336440225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704048914 ↔ P 6336440225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 19823735. -/
theorem cell9_meet : iter 21 704048914 = iter 21 6336440225 := by
  decide +kernel
/-- Cell 10 at j = 1193: u = 163 + 1193*2048 = 2443427, B = 1407414034, arrivals 151/151. -/
theorem cell10_arrivals :
    iter 151 1407414034 = 1 ∧ iter 151 12666726305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1407414034 ↔ P 12666726305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 1073594. -/
theorem cell10_meet : iter 69 1407414034 = iter 69 12666726305 := by
  decide +kernel
/-- Cell 11 at j = 1193: u = 1187 + 1193*4096 = 4887715, B = 2815323922, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 2815323922 = 1 ∧ iter 160 25337915297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2815323922 ↔ P 25337915297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 86, value 322499. -/
theorem cell11_meet : iter 86 2815323922 = iter 86 25337915297 := by
  decide +kernel
/-- Cell 12 at j = 1193: u = 7331 + 1193*8192 = 9780387, B = 5633502994, arrivals 169/234. -/
theorem cell12_arrivals :
    iter 169 5633502994 = 1 ∧ iter 234 50701526945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5633502994 ↔ P 50701526945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5633502994 ≠ iter k 50701526945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1193: u = 3235 + 1193*16384 = 19549347, B = 11260423954, arrivals 246/154. -/
theorem cell13_arrivals :
    iter 246 11260423954 = 1 ∧ iter 154 101343815585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11260423954 ↔ P 101343815585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 245, value 2. -/
theorem cell13_meet : iter 245 11260423954 = iter 245 101343815585 := by
  decide +kernel
/-- Cell 14 at j = 1193: u = 11427 + 1193*32768 = 39103651, B = 22523703058, arrivals 125/155. -/
theorem cell14_arrivals :
    iter 125 22523703058 = 1 ∧ iter 155 202713327521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22523703058 ↔ P 202713327521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 22523703058 = iter 154 202713327521 := by
  decide +kernel
/-- Cell 16 at j = 1193: u = 27811 + 1193*131072 = 156396707, B = 90084503314, arrivals 249/176. -/
theorem cell16_arrivals :
    iter 249 90084503314 = 1 ∧ iter 176 810760529825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90084503314 ↔ P 810760529825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 90084503314 ≠ iter k 810760529825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1193: u = 224419 + 1193*262144 = 312962211, B = 180266233618, arrivals 128/212. -/
theorem cell17_arrivals :
    iter 128 180266233618 = 1 ∧ iter 212 1622396102561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180266233618 ↔ P 1622396102561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 180266233618 = iter 211 1622396102561 := by
  decide +kernel
/-- Cell 18 at j = 1193: u = 93347 + 1193*524288 = 625568931, B = 360327704338, arrivals 159/213. -/
theorem cell18_arrivals :
    iter 159 360327704338 = 1 ∧ iter 213 3242949339041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360327704338 ↔ P 3242949339041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 360327704338 = iter 212 3242949339041 := by
  decide +kernel
/-- Cell 28 at j = 1193: u = 409824419 + 1193*452984832 = 540820728995, B = 311512739901202, arrivals 283/283. -/
theorem cell28_arrivals :
    iter 283 311512739901202 = 1 ∧ iter 283 2803614659110817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311512739901202 ↔ P 2803614659110817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 97567695794. -/
theorem cell28_meet : iter 37 311512739901202 = iter 37 2803614659110817 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1193: [12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5633502994 ≠ iter k 50701526945 ∧
    iter k 90084503314 ≠ iter k 810760529825 :=
  ⟨cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1193
