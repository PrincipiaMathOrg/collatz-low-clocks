set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3429.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3429, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3429 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3429.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3429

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










/-- Cell 0 at j = 3429: u = 0 + 3429*2 = 6858, B = 3950290, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 3950290 = 1 ∧ iter 130 35552609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3950290 ↔ P 35552609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 178166. -/
theorem cell0_meet : iter 33 3950290 = iter 33 35552609 := by
  decide +kernel
/-- Cell 1 at j = 3429: u = 1 + 3429*4 = 13717, B = 7901074, arrivals 96/150. -/
theorem cell1_arrivals :
    iter 96 7901074 = 1 ∧ iter 150 71109665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7901074 ↔ P 71109665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 7901074 = iter 149 71109665 := by
  decide +kernel
/-- Cell 2 at j = 3429: u = 7 + 3429*8 = 27439, B = 15804946, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 15804946 = 1 ∧ iter 170 142244513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15804946 ↔ P 142244513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 10973819. -/
theorem cell2_meet : iter 56 15804946 = iter 56 142244513 := by
  decide +kernel
/-- Cell 3 at j = 3429: u = 11 + 3429*16 = 54875, B = 31608082, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 31608082 = 1 ∧ iter 125 284472737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31608082 ↔ P 284472737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 3559925. -/
theorem cell3_meet : iter 19 31608082 = iter 19 284472737 := by
  decide +kernel
/-- Cell 4 at j = 3429: u = 19 + 3429*32 = 109747, B = 63214354, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 63214354 = 1 ∧ iter 88 568929185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63214354 ↔ P 568929185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 507431. -/
theorem cell4_meet : iter 45 63214354 = iter 45 568929185 := by
  decide +kernel
/-- Cell 5 at j = 3429: u = 3 + 3429*64 = 219459, B = 126408466, arrivals 219/89. -/
theorem cell5_arrivals :
    iter 219 126408466 = 1 ∧ iter 89 1137676193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126408466 ↔ P 1137676193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 126408466 = iter 218 1137676193 := by
  decide +kernel
/-- Cell 6 at j = 3429: u = 99 + 3429*128 = 439011, B = 252870418, arrivals 193/193. -/
theorem cell6_arrivals :
    iter 193 252870418 = 1 ∧ iter 193 2275833761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252870418 ↔ P 2275833761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 24030038. -/
theorem cell6_meet : iter 24 252870418 = iter 24 2275833761 := by
  decide +kernel
/-- Cell 7 at j = 3429: u = 35 + 3429*256 = 877859, B = 505646866, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 505646866 = 1 ∧ iter 137 4550821793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505646866 ↔ P 4550821793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 6757193. -/
theorem cell7_meet : iter 30 505646866 = iter 30 4550821793 := by
  decide +kernel
/-- Cell 8 at j = 3429: u = 419 + 3429*512 = 1756067, B = 1011494674, arrivals 149/157. -/
theorem cell8_arrivals :
    iter 149 1011494674 = 1 ∧ iter 157 9103452065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011494674 ↔ P 9103452065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1011494674 = iter 156 9103452065 := by
  decide +kernel
/-- Cell 9 at j = 3429: u = 675 + 3429*1024 = 3511971, B = 2022895378, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2022895378 = 1 ∧ iter 123 18206058401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2022895378 ↔ P 18206058401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 108131537. -/
theorem cell9_meet : iter 28 2022895378 = iter 28 18206058401 := by
  decide +kernel
/-- Cell 10 at j = 3429: u = 163 + 3429*2048 = 7022755, B = 4045106962, arrivals 140/273. -/
theorem cell10_arrivals :
    iter 140 4045106962 = 1 ∧ iter 273 36405962657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4045106962 ↔ P 36405962657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4045106962 ≠ iter k 36405962657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3429: u = 1187 + 3429*4096 = 14046371, B = 8090709778, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8090709778 = 1 ∧ iter 198 72816388001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8090709778 ↔ P 72816388001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 79, value 18083. -/
theorem cell11_meet : iter 79 8090709778 = iter 79 72816388001 := by
  decide +kernel
/-- Cell 12 at j = 3429: u = 7331 + 3429*8192 = 28097699, B = 16184274706, arrivals 142/218. -/
theorem cell12_arrivals :
    iter 142 16184274706 = 1 ∧ iter 218 145658472353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16184274706 ↔ P 145658472353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 16184274706 = iter 217 145658472353 := by
  decide +kernel
/-- Cell 13 at j = 3429: u = 3235 + 3429*16384 = 56183971, B = 32361967378, arrivals 143/111. -/
theorem cell13_arrivals :
    iter 143 32361967378 = 1 ∧ iter 111 291257706401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32361967378 ↔ P 291257706401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 32361967378 = iter 142 291257706401 := by
  decide +kernel
/-- Cell 14 at j = 3429: u = 11427 + 3429*32768 = 112372899, B = 64726789906, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 64726789906 = 1 ∧ iter 163 582541109153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64726789906 ↔ P 582541109153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 648730451. -/
theorem cell14_meet : iter 32 64726789906 = iter 32 582541109153 := by
  decide +kernel
/-- Cell 16 at j = 3429: u = 27811 + 3429*131072 = 449473699, B = 258896850706, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 258896850706 = 1 ∧ iter 165 2330071656353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258896850706 ↔ P 2330071656353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 94, value 115850. -/
theorem cell16_meet : iter 94 258896850706 = iter 94 2330071656353 := by
  decide +kernel
/-- Cell 17 at j = 3429: u = 224419 + 3429*262144 = 899116195, B = 517890928402, arrivals 147/212. -/
theorem cell17_arrivals :
    iter 147 517890928402 = 1 ∧ iter 212 4661018355617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517890928402 ↔ P 4661018355617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 517890928402 ≠ iter k 4661018355617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3429: u = 93347 + 3429*524288 = 1797876899, B = 1035577093906, arrivals 205/132. -/
theorem cell18_arrivals :
    iter 205 1035577093906 = 1 ∧ iter 132 9320193845153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035577093906 ↔ P 9320193845153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1035577093906 ≠ iter k 9320193845153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3429: u = 409824419 + 3429*452984832 = 1553694813347, B = 894928212487954, arrivals 175/121. -/
theorem cell28_arrivals :
    iter 175 894928212487954 = 1 ∧ iter 121 8054353912391585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894928212487954 ↔ P 8054353912391585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2. -/
theorem cell28_meet : iter 174 894928212487954 = iter 174 8054353912391585 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3429: [10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4045106962 ≠ iter k 36405962657 ∧
    iter k 517890928402 ≠ iter k 4661018355617 ∧
    iter k 1035577093906 ≠ iter k 9320193845153 :=
  ⟨cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3429
