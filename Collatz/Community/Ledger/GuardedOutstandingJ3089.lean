set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3089.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3089, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3089 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3089.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3089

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










/-- Cell 0 at j = 3089: u = 0 + 3089*2 = 6178, B = 3558610, arrivals 198/171. -/
theorem cell0_arrivals :
    iter 198 3558610 = 1 ∧ iter 171 32027489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3558610 ↔ P 32027489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3558610 ≠ iter k 32027489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3089: u = 1 + 3089*4 = 12357, B = 7117714, arrivals 69/210. -/
theorem cell1_arrivals :
    iter 69 7117714 = 1 ∧ iter 210 64059425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7117714 ↔ P 64059425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7117714 ≠ iter k 64059425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3089: u = 7 + 3089*8 = 24719, B = 14238226, arrivals 70/173. -/
theorem cell2_arrivals :
    iter 70 14238226 = 1 ∧ iter 173 128144033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14238226 ↔ P 128144033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14238226 ≠ iter k 128144033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3089: u = 11 + 3089*16 = 49435, B = 28474642, arrivals 212/212. -/
theorem cell3_arrivals :
    iter 212 28474642 = 1 ∧ iter 212 256271777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28474642 ↔ P 256271777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 781949. -/
theorem cell3_meet : iter 67 28474642 = iter 67 256271777 := by
  decide +kernel
/-- Cell 4 at j = 3089: u = 19 + 3089*32 = 98867, B = 56947474, arrivals 175/175. -/
theorem cell4_arrivals :
    iter 175 56947474 = 1 ∧ iter 175 512527265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56947474 ↔ P 512527265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 7215554. -/
theorem cell4_meet : iter 22 56947474 = iter 22 512527265 := by
  decide +kernel
/-- Cell 5 at j = 3089: u = 3 + 3089*64 = 197699, B = 113874706, arrivals 271/76. -/
theorem cell5_arrivals :
    iter 271 113874706 = 1 ∧ iter 76 1024872353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113874706 ↔ P 1024872353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113874706 ≠ iter k 1024872353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3089: u = 99 + 3089*128 = 395491, B = 227802898, arrivals 215/215. -/
theorem cell6_arrivals :
    iter 215 227802898 = 1 ∧ iter 215 2050226081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227802898 ↔ P 2050226081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 3905435. -/
theorem cell6_meet : iter 55 227802898 = iter 55 2050226081 := by
  decide +kernel
/-- Cell 7 at j = 3089: u = 35 + 3089*256 = 790819, B = 455511826, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 455511826 = 1 ∧ iter 143 4099606433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455511826 ↔ P 4099606433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 68403926. -/
theorem cell7_meet : iter 17 455511826 = iter 17 4099606433 := by
  decide +kernel
/-- Cell 8 at j = 3089: u = 419 + 3089*512 = 1581987, B = 911224594, arrivals 179/171. -/
theorem cell8_arrivals :
    iter 179 911224594 = 1 ∧ iter 171 8201021345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911224594 ↔ P 8201021345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 911224594 = iter 178 8201021345 := by
  decide +kernel
/-- Cell 9 at j = 3089: u = 675 + 3089*1024 = 3163811, B = 1822355218, arrivals 180/218. -/
theorem cell9_arrivals :
    iter 180 1822355218 = 1 ∧ iter 218 16401196961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1822355218 ↔ P 16401196961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1822355218 = iter 217 16401196961 := by
  decide +kernel
/-- Cell 10 at j = 3089: u = 163 + 3089*2048 = 6326435, B = 3644026642, arrivals 81/276. -/
theorem cell10_arrivals :
    iter 81 3644026642 = 1 ∧ iter 276 32796239777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3644026642 ↔ P 32796239777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3644026642 ≠ iter k 32796239777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3089: u = 1187 + 3089*4096 = 12653731, B = 7288549138, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7288549138 = 1 ∧ iter 125 65596942241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7288549138 ↔ P 65596942241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 97400243. -/
theorem cell11_meet : iter 30 7288549138 = iter 30 65596942241 := by
  decide +kernel
/-- Cell 12 at j = 3089: u = 7331 + 3089*8192 = 25312419, B = 14579953426, arrivals 145/210. -/
theorem cell12_arrivals :
    iter 145 14579953426 = 1 ∧ iter 210 131219580833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14579953426 ↔ P 131219580833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14579953426 ≠ iter k 131219580833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3089: u = 3235 + 3089*16384 = 50613411, B = 29153324818, arrivals 211/268. -/
theorem cell13_arrivals :
    iter 211 29153324818 = 1 ∧ iter 268 262379923361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29153324818 ↔ P 262379923361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29153324818 ≠ iter k 262379923361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3089: u = 11427 + 3089*32768 = 101231779, B = 58309504786, arrivals 223/212. -/
theorem cell14_arrivals :
    iter 223 58309504786 = 1 ∧ iter 212 524785543073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58309504786 ↔ P 524785543073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58309504786 ≠ iter k 524785543073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3089: u = 27811 + 3089*131072 = 404909219, B = 233227710226, arrivals 206/114. -/
theorem cell16_arrivals :
    iter 206 233227710226 = 1 ∧ iter 114 2099049392033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233227710226 ↔ P 2099049392033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 233227710226 = iter 205 2099049392033 := by
  decide +kernel
/-- Cell 17 at j = 3089: u = 224419 + 3089*262144 = 809987235, B = 466552647442, arrivals 188/180. -/
theorem cell17_arrivals :
    iter 188 466552647442 = 1 ∧ iter 180 4198973826977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466552647442 ↔ P 4198973826977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 466552647442 = iter 187 4198973826977 := by
  decide +kernel
/-- Cell 18 at j = 3089: u = 93347 + 3089*524288 = 1619618979, B = 932900531986, arrivals 216/254. -/
theorem cell18_arrivals :
    iter 216 932900531986 = 1 ∧ iter 254 8396104787873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932900531986 ↔ P 8396104787873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 932900531986 = iter 253 8396104787873 := by
  decide +kernel
/-- Cell 28 at j = 3089: u = 409824419 + 3089*452984832 = 1399679970467, B = 806215662989074, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 806215662989074 = 1 ∧ iter 175 7255940966901665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806215662989074 ↔ P 7255940966901665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 106528363994. -/
theorem cell28_meet : iter 43 806215662989074 = iter 43 7255940966901665 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3089: [0, 1, 2, 5, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3558610 ≠ iter k 32027489 ∧
    iter k 7117714 ≠ iter k 64059425 ∧
    iter k 14238226 ≠ iter k 128144033 ∧
    iter k 113874706 ≠ iter k 1024872353 ∧
    iter k 3644026642 ≠ iter k 32796239777 ∧
    iter k 14579953426 ≠ iter k 131219580833 ∧
    iter k 29153324818 ≠ iter k 262379923361 ∧
    iter k 58309504786 ≠ iter k 524785543073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3089
