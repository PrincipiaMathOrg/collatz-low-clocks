set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 315.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 315, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 315 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 315.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ315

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










/-- Cell 0 at j = 315: u = 0 + 315*2 = 630, B = 362962, arrivals 63/82. -/
theorem cell0_arrivals :
    iter 63 362962 = 1 ∧ iter 82 3266657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362962 ↔ P 3266657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 362962 ≠ iter k 3266657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 315: u = 1 + 315*4 = 1261, B = 726418, arrivals 110/129. -/
theorem cell1_arrivals :
    iter 110 726418 = 1 ∧ iter 129 6537761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726418 ↔ P 6537761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 726418 ≠ iter k 6537761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 315: u = 7 + 315*8 = 2527, B = 1455634, arrivals 100/241. -/
theorem cell2_arrivals :
    iter 100 1455634 = 1 ∧ iter 241 13100705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1455634 ↔ P 13100705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1455634 ≠ iter k 13100705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 315: u = 11 + 315*16 = 5051, B = 2909458, arrivals 185/112. -/
theorem cell3_arrivals :
    iter 185 2909458 = 1 ∧ iter 112 26185121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2909458 ↔ P 26185121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2909458 ≠ iter k 26185121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 315: u = 19 + 315*32 = 10099, B = 5817106, arrivals 102/121. -/
theorem cell4_arrivals :
    iter 102 5817106 = 1 ∧ iter 121 52353953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5817106 ↔ P 52353953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5817106 ≠ iter k 52353953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 315: u = 3 + 315*64 = 20163, B = 11613970, arrivals 87/160. -/
theorem cell5_arrivals :
    iter 87 11613970 = 1 ∧ iter 160 104525729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11613970 ↔ P 104525729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11613970 ≠ iter k 104525729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 315: u = 99 + 315*128 = 40419, B = 23281426, arrivals 226/118. -/
theorem cell6_arrivals :
    iter 226 23281426 = 1 ∧ iter 118 209532833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23281426 ↔ P 209532833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 23281426 = iter 225 209532833 := by
  decide +kernel
/-- Cell 7 at j = 315: u = 35 + 315*256 = 80675, B = 46468882, arrivals 124/208. -/
theorem cell7_arrivals :
    iter 124 46468882 = 1 ∧ iter 208 418219937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46468882 ↔ P 418219937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 207, value 2. -/
theorem cell7_meet : iter 207 46468882 = iter 207 418219937 := by
  decide +kernel
/-- Cell 8 at j = 315: u = 419 + 315*512 = 161699, B = 93138706, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 93138706 = 1 ∧ iter 144 838248353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93138706 ↔ P 838248353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 974. -/
theorem cell8_meet : iter 53 93138706 = iter 53 838248353 := by
  decide +kernel
/-- Cell 9 at j = 315: u = 675 + 315*1024 = 323235, B = 186183442, arrivals 145/137. -/
theorem cell9_arrivals :
    iter 145 186183442 = 1 ∧ iter 137 1675650977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186183442 ↔ P 1675650977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 186183442 = iter 144 1675650977 := by
  decide +kernel
/-- Cell 10 at j = 315: u = 163 + 315*2048 = 645283, B = 371683090, arrivals 127/154. -/
theorem cell10_arrivals :
    iter 127 371683090 = 1 ∧ iter 154 3345147809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371683090 ↔ P 3345147809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 371683090 ≠ iter k 3345147809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 315: u = 1187 + 315*4096 = 1291427, B = 743862034, arrivals 139/93. -/
theorem cell11_arrivals :
    iter 139 743862034 = 1 ∧ iter 93 6694758305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743862034 ↔ P 6694758305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 743862034 = iter 138 6694758305 := by
  decide +kernel
/-- Cell 12 at j = 315: u = 7331 + 315*8192 = 2587811, B = 1490579218, arrivals 208/129. -/
theorem cell12_arrivals :
    iter 208 1490579218 = 1 ∧ iter 129 13415212961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1490579218 ↔ P 13415212961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1490579218 ≠ iter k 13415212961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 315: u = 3235 + 315*16384 = 5164195, B = 2974576402, arrivals 130/233. -/
theorem cell13_arrivals :
    iter 130 2974576402 = 1 ∧ iter 233 26771187617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2974576402 ↔ P 26771187617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2974576402 ≠ iter k 26771187617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 315: u = 11427 + 315*32768 = 10333347, B = 5952007954, arrivals 112/150. -/
theorem cell14_arrivals :
    iter 112 5952007954 = 1 ∧ iter 150 53568071585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5952007954 ↔ P 53568071585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 5952007954 = iter 149 53568071585 := by
  decide +kernel
/-- Cell 16 at j = 315: u = 27811 + 315*131072 = 41315491, B = 23797722898, arrivals 98/98. -/
theorem cell16_arrivals :
    iter 98 23797722898 = 1 ∧ iter 98 214179506081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23797722898 ↔ P 214179506081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 47114066. -/
theorem cell16_meet : iter 28 23797722898 = iter 28 214179506081 := by
  decide +kernel
/-- Cell 17 at j = 315: u = 224419 + 315*262144 = 82799779, B = 47692672786, arrivals 199/213. -/
theorem cell17_arrivals :
    iter 199 47692672786 = 1 ∧ iter 213 429234055073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47692672786 ↔ P 429234055073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 47692672786 = iter 212 429234055073 := by
  decide +kernel
/-- Cell 18 at j = 315: u = 93347 + 315*524288 = 165244067, B = 95180582674, arrivals 219/192. -/
theorem cell18_arrivals :
    iter 219 95180582674 = 1 ∧ iter 192 856625244065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95180582674 ↔ P 856625244065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 95180582674 ≠ iter k 856625244065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 315: u = 409824419 + 315*452984832 = 143100046499, B = 82425626783506, arrivals 159/219. -/
theorem cell28_arrivals :
    iter 159 82425626783506 = 1 ∧ iter 219 741830641051553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82425626783506 ↔ P 741830641051553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 2. -/
theorem cell28_meet : iter 218 82425626783506 = iter 218 741830641051553 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 315: [0, 1, 2, 3, 4, 5, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 362962 ≠ iter k 3266657 ∧
    iter k 726418 ≠ iter k 6537761 ∧
    iter k 1455634 ≠ iter k 13100705 ∧
    iter k 2909458 ≠ iter k 26185121 ∧
    iter k 5817106 ≠ iter k 52353953 ∧
    iter k 11613970 ≠ iter k 104525729 ∧
    iter k 371683090 ≠ iter k 3345147809 ∧
    iter k 1490579218 ≠ iter k 13415212961 ∧
    iter k 2974576402 ≠ iter k 26771187617 ∧
    iter k 95180582674 ≠ iter k 856625244065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ315
