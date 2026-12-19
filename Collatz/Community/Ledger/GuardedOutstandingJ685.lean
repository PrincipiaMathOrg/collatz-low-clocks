set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 685.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 685, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 685 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 685.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ685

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










/-- Cell 0 at j = 685: u = 0 + 685*2 = 1370, B = 789202, arrivals 61/83. -/
theorem cell0_arrivals :
    iter 61 789202 = 1 ∧ iter 83 7102817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789202 ↔ P 7102817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 789202 = iter 82 7102817 := by
  decide +kernel
/-- Cell 1 at j = 685: u = 1 + 685*4 = 2741, B = 1578898, arrivals 108/192. -/
theorem cell1_arrivals :
    iter 108 1578898 = 1 ∧ iter 192 14210081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1578898 ↔ P 14210081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 191, value 2. -/
theorem cell1_meet : iter 191 1578898 = iter 191 14210081 := by
  decide +kernel
/-- Cell 2 at j = 685: u = 7 + 685*8 = 5487, B = 3160594, arrivals 109/174. -/
theorem cell2_arrivals :
    iter 109 3160594 = 1 ∧ iter 174 28445345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3160594 ↔ P 28445345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3160594 ≠ iter k 28445345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 685: u = 11 + 685*16 = 10971, B = 6319378, arrivals 170/170. -/
theorem cell3_arrivals :
    iter 170 6319378 = 1 ∧ iter 170 56874401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6319378 ↔ P 56874401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 770411. -/
theorem cell3_meet : iter 49 6319378 = iter 49 56874401 := by
  decide +kernel
/-- Cell 4 at j = 685: u = 19 + 685*32 = 21939, B = 12636946, arrivals 130/119. -/
theorem cell4_arrivals :
    iter 130 12636946 = 1 ∧ iter 119 113732513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12636946 ↔ P 113732513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12636946 ≠ iter k 113732513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 685: u = 3 + 685*64 = 43843, B = 25253650, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 25253650 = 1 ∧ iter 150 227282849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25253650 ↔ P 227282849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 2024858. -/
theorem cell5_meet : iter 29 25253650 = iter 29 227282849 := by
  decide +kernel
/-- Cell 6 at j = 685: u = 99 + 685*128 = 87779, B = 50560786, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 50560786 = 1 ∧ iter 178 455047073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50560786 ↔ P 455047073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 5130848. -/
theorem cell6_meet : iter 35 50560786 = iter 35 455047073 := by
  decide +kernel
/-- Cell 7 at j = 685: u = 35 + 685*256 = 175395, B = 101027602, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 101027602 = 1 ∧ iter 152 909248417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101027602 ↔ P 909248417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 82, value 2288. -/
theorem cell7_meet : iter 82 101027602 = iter 82 909248417 := by
  decide +kernel
/-- Cell 8 at j = 685: u = 419 + 685*512 = 351139, B = 202256146, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 202256146 = 1 ∧ iter 180 1820305313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202256146 ↔ P 1820305313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 10298. -/
theorem cell8_meet : iter 84 202256146 = iter 84 1820305313 := by
  decide +kernel
/-- Cell 9 at j = 685: u = 675 + 685*1024 = 702115, B = 404418322, arrivals 135/162. -/
theorem cell9_arrivals :
    iter 135 404418322 = 1 ∧ iter 162 3639764897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404418322 ↔ P 3639764897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 404418322 ≠ iter k 3639764897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 685: u = 163 + 685*2048 = 1403043, B = 808152850, arrivals 155/166. -/
theorem cell10_arrivals :
    iter 155 808152850 = 1 ∧ iter 166 7273375649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808152850 ↔ P 7273375649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 808152850 ≠ iter k 7273375649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 685: u = 1187 + 685*4096 = 2806947, B = 1616801554, arrivals 137/164. -/
theorem cell11_arrivals :
    iter 137 1616801554 = 1 ∧ iter 164 14551213985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1616801554 ↔ P 14551213985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1616801554 ≠ iter k 14551213985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 685: u = 7331 + 685*8192 = 5618851, B = 3236458258, arrivals 184/179. -/
theorem cell12_arrivals :
    iter 184 3236458258 = 1 ∧ iter 179 29128124321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3236458258 ↔ P 29128124321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3236458258 ≠ iter k 29128124321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 685: u = 3235 + 685*16384 = 11226275, B = 6466334482, arrivals 166/231. -/
theorem cell13_arrivals :
    iter 166 6466334482 = 1 ∧ iter 231 58197010337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6466334482 ↔ P 58197010337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6466334482 ≠ iter k 58197010337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 685: u = 11427 + 685*32768 = 22457507, B = 12935524114, arrivals 167/129. -/
theorem cell14_arrivals :
    iter 167 12935524114 = 1 ∧ iter 129 116419717025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12935524114 ↔ P 116419717025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 12935524114 = iter 166 116419717025 := by
  decide +kernel
/-- Cell 16 at j = 685: u = 27811 + 685*131072 = 89812131, B = 51731787538, arrivals 99/99. -/
theorem cell16_arrivals :
    iter 99 51731787538 = 1 ∧ iter 99 465586087841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51731787538 ↔ P 465586087841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 24304070. -/
theorem cell16_meet : iter 38 51731787538 = iter 38 465586087841 := by
  decide +kernel
/-- Cell 17 at j = 685: u = 224419 + 685*262144 = 179793059, B = 103560802066, arrivals 116/189. -/
theorem cell17_arrivals :
    iter 116 103560802066 = 1 ∧ iter 189 932047218593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103560802066 ↔ P 932047218593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 103560802066 ≠ iter k 932047218593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 685: u = 93347 + 685*524288 = 359230627, B = 206916841234, arrivals 136/274. -/
theorem cell18_arrivals :
    iter 136 206916841234 = 1 ∧ iter 274 1862251571105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206916841234 ↔ P 1862251571105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 273, value 2. -/
theorem cell18_meet : iter 273 206916841234 = iter 273 1862251571105 := by
  decide +kernel
/-- Cell 28 at j = 685: u = 409824419 + 685*452984832 = 310704434339, B = 178965754179346, arrivals 214/190. -/
theorem cell28_arrivals :
    iter 214 178965754179346 = 1 ∧ iter 190 1610691787614113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178965754179346 ↔ P 1610691787614113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 178965754179346 = iter 213 1610691787614113 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 685: [2, 4, 9, 10, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3160594 ≠ iter k 28445345 ∧
    iter k 12636946 ≠ iter k 113732513 ∧
    iter k 404418322 ≠ iter k 3639764897 ∧
    iter k 808152850 ≠ iter k 7273375649 ∧
    iter k 1616801554 ≠ iter k 14551213985 ∧
    iter k 3236458258 ≠ iter k 29128124321 ∧
    iter k 6466334482 ≠ iter k 58197010337 ∧
    iter k 103560802066 ≠ iter k 932047218593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ685
