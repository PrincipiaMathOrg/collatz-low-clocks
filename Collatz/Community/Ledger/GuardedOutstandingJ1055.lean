set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1055.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1055, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1055 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1055.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1055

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










/-- Cell 0 at j = 1055: u = 0 + 1055*2 = 2110, B = 1215442, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 1215442 = 1 ∧ iter 144 10938977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215442 ↔ P 10938977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 1883. -/
theorem cell0_meet : iter 87 1215442 = iter 87 10938977 := by
  decide +kernel
/-- Cell 1 at j = 1055: u = 1 + 1055*4 = 4221, B = 2431378, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2431378 = 1 ∧ iter 77 21882401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2431378 ↔ P 21882401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 344. -/
theorem cell1_meet : iter 54 2431378 = iter 54 21882401 := by
  decide +kernel
/-- Cell 2 at j = 1055: u = 7 + 1055*8 = 8447, B = 4865554, arrivals 70/154. -/
theorem cell2_arrivals :
    iter 70 4865554 = 1 ∧ iter 154 43789985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4865554 ↔ P 43789985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4865554 = iter 153 43789985 := by
  decide +kernel
/-- Cell 3 at j = 1055: u = 11 + 1055*16 = 16891, B = 9729298, arrivals 131/79. -/
theorem cell3_arrivals :
    iter 131 9729298 = 1 ∧ iter 79 87563681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9729298 ↔ P 87563681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 9729298 = iter 130 87563681 := by
  decide +kernel
/-- Cell 4 at j = 1055: u = 19 + 1055*32 = 33779, B = 19456786, arrivals 80/221. -/
theorem cell4_arrivals :
    iter 80 19456786 = 1 ∧ iter 221 175111073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19456786 ↔ P 175111073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19456786 ≠ iter k 175111073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1055: u = 3 + 1055*64 = 67523, B = 38893330, arrivals 149/138. -/
theorem cell5_arrivals :
    iter 149 38893330 = 1 ∧ iter 138 350039969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38893330 ↔ P 350039969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38893330 ≠ iter k 350039969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1055: u = 99 + 1055*128 = 135139, B = 77840146, arrivals 139/120. -/
theorem cell6_arrivals :
    iter 139 77840146 = 1 ∧ iter 120 700561313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77840146 ↔ P 700561313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 77840146 ≠ iter k 700561313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1055: u = 35 + 1055*256 = 270115, B = 155586322, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 155586322 = 1 ∧ iter 151 1400276897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155586322 ↔ P 1400276897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 35046452. -/
theorem cell7_meet : iter 18 155586322 = iter 18 1400276897 := by
  decide +kernel
/-- Cell 8 at j = 1055: u = 419 + 1055*512 = 540579, B = 311373586, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 311373586 = 1 ∧ iter 136 2802362273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311373586 ↔ P 2802362273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 61715. -/
theorem cell8_meet : iter 44 311373586 = iter 44 2802362273 := by
  decide +kernel
/-- Cell 9 at j = 1055: u = 675 + 1055*1024 = 1080995, B = 622653202, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 622653202 = 1 ∧ iter 88 5603878817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622653202 ↔ P 5603878817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 1755170. -/
theorem cell9_meet : iter 37 622653202 = iter 37 5603878817 := by
  decide +kernel
/-- Cell 10 at j = 1055: u = 163 + 1055*2048 = 2160803, B = 1244622610, arrivals 124/135. -/
theorem cell10_arrivals :
    iter 124 1244622610 = 1 ∧ iter 135 11201603489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244622610 ↔ P 11201603489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1244622610 ≠ iter k 11201603489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1055: u = 1187 + 1055*4096 = 4322467, B = 2489741074, arrivals 163/155. -/
theorem cell11_arrivals :
    iter 163 2489741074 = 1 ∧ iter 155 22407669665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2489741074 ↔ P 22407669665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 2489741074 = iter 162 22407669665 := by
  decide +kernel
/-- Cell 12 at j = 1055: u = 7331 + 1055*8192 = 8649891, B = 4982337298, arrivals 80/126. -/
theorem cell12_arrivals :
    iter 80 4982337298 = 1 ∧ iter 126 44841035681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4982337298 ↔ P 44841035681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 4982337298 = iter 125 44841035681 := by
  decide +kernel
/-- Cell 13 at j = 1055: u = 3235 + 1055*16384 = 17288355, B = 9958092562, arrivals 157/138. -/
theorem cell13_arrivals :
    iter 157 9958092562 = 1 ∧ iter 138 89622833057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9958092562 ↔ P 89622833057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9958092562 ≠ iter k 89622833057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1055: u = 11427 + 1055*32768 = 34581667, B = 19919040274, arrivals 158/226. -/
theorem cell14_arrivals :
    iter 158 19919040274 = 1 ∧ iter 226 179271362465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19919040274 ↔ P 179271362465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 19919040274 = iter 225 179271362465 := by
  decide +kernel
/-- Cell 16 at j = 1055: u = 27811 + 1055*131072 = 138308771, B = 79665852178, arrivals 160/103. -/
theorem cell16_arrivals :
    iter 160 79665852178 = 1 ∧ iter 103 716992669601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79665852178 ↔ P 716992669601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 79665852178 ≠ iter k 716992669601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1055: u = 224419 + 1055*262144 = 276786339, B = 159428931346, arrivals 145/215. -/
theorem cell17_arrivals :
    iter 145 159428931346 = 1 ∧ iter 215 1434860382113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159428931346 ↔ P 1434860382113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 159428931346 = iter 214 1434860382113 := by
  decide +kernel
/-- Cell 18 at j = 1055: u = 93347 + 1055*524288 = 553217187, B = 318653099794, arrivals 162/208. -/
theorem cell18_arrivals :
    iter 162 318653099794 = 1 ∧ iter 208 2867877898145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318653099794 ↔ P 2867877898145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 318653099794 = iter 207 2867877898145 := by
  decide +kernel
/-- Cell 28 at j = 1055: u = 409824419 + 1055*452984832 = 478308822179, B = 275505881575186, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 275505881575186 = 1 ∧ iter 278 2479552934176673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275505881575186 ↔ P 2479552934176673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 4319378102. -/
theorem cell28_meet : iter 54 275505881575186 = iter 54 2479552934176673 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1055: [4, 5, 6, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19456786 ≠ iter k 175111073 ∧
    iter k 38893330 ≠ iter k 350039969 ∧
    iter k 77840146 ≠ iter k 700561313 ∧
    iter k 1244622610 ≠ iter k 11201603489 ∧
    iter k 9958092562 ≠ iter k 89622833057 ∧
    iter k 79665852178 ≠ iter k 716992669601 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1055
