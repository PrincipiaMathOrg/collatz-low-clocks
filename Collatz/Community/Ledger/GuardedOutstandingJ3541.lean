set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3541.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3541, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3541 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3541.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3541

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










/-- Cell 0 at j = 3541: u = 0 + 3541*2 = 7082, B = 4079314, arrivals 130/168. -/
theorem cell0_arrivals :
    iter 130 4079314 = 1 ∧ iter 168 36713825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4079314 ↔ P 36713825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4079314 = iter 167 36713825 := by
  decide +kernel
/-- Cell 1 at j = 3541: u = 1 + 3541*4 = 14165, B = 8159122, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 8159122 = 1 ∧ iter 96 73432097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8159122 ↔ P 73432097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 65495. -/
theorem cell1_meet : iter 45 8159122 = iter 45 73432097 := by
  decide +kernel
/-- Cell 2 at j = 3541: u = 7 + 3541*8 = 28335, B = 16321042, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16321042 = 1 ∧ iter 94 146889377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16321042 ↔ P 146889377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 349364. -/
theorem cell2_meet : iter 42 16321042 = iter 42 146889377 := by
  decide +kernel
/-- Cell 3 at j = 3541: u = 11 + 3541*16 = 56667, B = 32640274, arrivals 152/133. -/
theorem cell3_arrivals :
    iter 152 32640274 = 1 ∧ iter 133 293762465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32640274 ↔ P 293762465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32640274 ≠ iter k 293762465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3541: u = 19 + 3541*32 = 113331, B = 65278738, arrivals 172/88. -/
theorem cell4_arrivals :
    iter 172 65278738 = 1 ∧ iter 88 587508641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65278738 ↔ P 587508641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 65278738 = iter 171 587508641 := by
  decide +kernel
/-- Cell 5 at j = 3541: u = 3 + 3541*64 = 226627, B = 130537234, arrivals 89/135. -/
theorem cell5_arrivals :
    iter 89 130537234 = 1 ∧ iter 135 1174835105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130537234 ↔ P 1174835105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 130537234 = iter 134 1174835105 := by
  decide +kernel
/-- Cell 6 at j = 3541: u = 99 + 3541*128 = 453347, B = 261127954, arrivals 136/101. -/
theorem cell6_arrivals :
    iter 136 261127954 = 1 ∧ iter 101 2350151585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261127954 ↔ P 2350151585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 261127954 ≠ iter k 2350151585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3541: u = 35 + 3541*256 = 906531, B = 522161938, arrivals 175/148. -/
theorem cell7_arrivals :
    iter 175 522161938 = 1 ∧ iter 148 4699457441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522161938 ↔ P 4699457441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 522161938 ≠ iter k 4699457441 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3541: u = 419 + 3541*512 = 1813411, B = 1044524818, arrivals 100/157. -/
theorem cell8_arrivals :
    iter 100 1044524818 = 1 ∧ iter 157 9400723361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044524818 ↔ P 9400723361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1044524818 ≠ iter k 9400723361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3541: u = 675 + 3541*1024 = 3626659, B = 2088955666, arrivals 85/85. -/
theorem cell9_arrivals :
    iter 85 2088955666 = 1 ∧ iter 85 18800600993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2088955666 ↔ P 18800600993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 44113664. -/
theorem cell9_meet : iter 23 2088955666 = iter 23 18800600993 := by
  decide +kernel
/-- Cell 10 at j = 3541: u = 163 + 3541*2048 = 7252131, B = 4177227538, arrivals 197/178. -/
theorem cell10_arrivals :
    iter 197 4177227538 = 1 ∧ iter 178 37595047841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4177227538 ↔ P 37595047841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4177227538 ≠ iter k 37595047841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3541: u = 1187 + 3541*4096 = 14505123, B = 8354950930, arrivals 160/198. -/
theorem cell11_arrivals :
    iter 160 8354950930 = 1 ∧ iter 198 75194558369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8354950930 ↔ P 75194558369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 8354950930 = iter 197 75194558369 := by
  decide +kernel
/-- Cell 12 at j = 3541: u = 7331 + 3541*8192 = 29015203, B = 16712757010, arrivals 104/245. -/
theorem cell12_arrivals :
    iter 104 16712757010 = 1 ∧ iter 245 150414813089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16712757010 ↔ P 150414813089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16712757010 ≠ iter k 150414813089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3541: u = 3235 + 3541*16384 = 58018979, B = 33418931986, arrivals 143/181. -/
theorem cell13_arrivals :
    iter 143 33418931986 = 1 ∧ iter 181 300770387873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33418931986 ↔ P 300770387873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 33418931986 = iter 180 300770387873 := by
  decide +kernel
/-- Cell 14 at j = 3541: u = 11427 + 3541*32768 = 116042915, B = 66840719122, arrivals 171/228. -/
theorem cell14_arrivals :
    iter 171 66840719122 = 1 ∧ iter 228 601566472097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66840719122 ↔ P 601566472097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66840719122 ≠ iter k 601566472097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3541: u = 27811 + 3541*131072 = 464153763, B = 267352567570, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 267352567570 = 1 ∧ iter 146 2406173108129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267352567570 ↔ P 2406173108129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 101. -/
theorem cell16_meet : iter 128 267352567570 = iter 128 2406173108129 := by
  decide +kernel
/-- Cell 17 at j = 3541: u = 224419 + 3541*262144 = 928476323, B = 534802362130, arrivals 101/147. -/
theorem cell17_arrivals :
    iter 101 534802362130 = 1 ∧ iter 147 4813221259169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534802362130 ↔ P 4813221259169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 534802362130 = iter 146 4813221259169 := by
  decide +kernel
/-- Cell 18 at j = 3541: u = 93347 + 3541*524288 = 1856597155, B = 1069399961362, arrivals 186/148. -/
theorem cell18_arrivals :
    iter 186 1069399961362 = 1 ∧ iter 148 9624599652257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069399961362 ↔ P 9624599652257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1069399961362 = iter 185 9624599652257 := by
  decide +kernel
/-- Cell 28 at j = 3541: u = 409824419 + 3541*452984832 = 1604429114531, B = 924151169969938, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 924151169969938 = 1 ∧ iter 172 8317360529729441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924151169969938 ↔ P 8317360529729441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 30527908580. -/
theorem cell28_meet : iter 45 924151169969938 = iter 45 8317360529729441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3541: [3, 6, 7, 8, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32640274 ≠ iter k 293762465 ∧
    iter k 261127954 ≠ iter k 2350151585 ∧
    iter k 522161938 ≠ iter k 4699457441 ∧
    iter k 1044524818 ≠ iter k 9400723361 ∧
    iter k 4177227538 ≠ iter k 37595047841 ∧
    iter k 16712757010 ≠ iter k 150414813089 ∧
    iter k 66840719122 ≠ iter k 601566472097 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3541
