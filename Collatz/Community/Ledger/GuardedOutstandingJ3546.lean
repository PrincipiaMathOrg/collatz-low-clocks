set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3546.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3546, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3546 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3546.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3546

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










/-- Cell 0 at j = 3546: u = 0 + 3546*2 = 7092, B = 4085074, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 4085074 = 1 ∧ iter 111 36765665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4085074 ↔ P 36765665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 79, value 740. -/
theorem cell0_meet : iter 79 4085074 = iter 79 36765665 := by
  decide +kernel
/-- Cell 1 at j = 3546: u = 1 + 3546*4 = 14185, B = 8170642, arrivals 112/123. -/
theorem cell1_arrivals :
    iter 112 8170642 = 1 ∧ iter 123 73535777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8170642 ↔ P 73535777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8170642 ≠ iter k 73535777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3546: u = 7 + 3546*8 = 28375, B = 16344082, arrivals 75/235. -/
theorem cell2_arrivals :
    iter 75 16344082 = 1 ∧ iter 235 147096737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16344082 ↔ P 147096737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 234, value 2. -/
theorem cell2_meet : iter 234 16344082 = iter 234 147096737 := by
  decide +kernel
/-- Cell 3 at j = 3546: u = 11 + 3546*16 = 56747, B = 32686354, arrivals 125/79. -/
theorem cell3_arrivals :
    iter 125 32686354 = 1 ∧ iter 79 294177185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32686354 ↔ P 294177185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 32686354 = iter 124 294177185 := by
  decide +kernel
/-- Cell 4 at j = 3546: u = 19 + 3546*32 = 113491, B = 65370898, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 65370898 = 1 ∧ iter 115 588338081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65370898 ↔ P 588338081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 354602. -/
theorem cell4_meet : iter 63 65370898 = iter 63 588338081 := by
  decide +kernel
/-- Cell 5 at j = 3546: u = 3 + 3546*64 = 226947, B = 130721554, arrivals 81/81. -/
theorem cell5_arrivals :
    iter 81 130721554 = 1 ∧ iter 81 1176493985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130721554 ↔ P 1176493985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 103637. -/
theorem cell5_meet : iter 42 130721554 = iter 42 1176493985 := by
  decide +kernel
/-- Cell 6 at j = 3546: u = 99 + 3546*128 = 453987, B = 261496594, arrivals 128/220. -/
theorem cell6_arrivals :
    iter 128 261496594 = 1 ∧ iter 220 2353469345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261496594 ↔ P 2353469345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 219, value 2. -/
theorem cell6_meet : iter 219 261496594 = iter 219 2353469345 := by
  decide +kernel
/-- Cell 7 at j = 3546: u = 35 + 3546*256 = 907811, B = 522899218, arrivals 118/129. -/
theorem cell7_arrivals :
    iter 118 522899218 = 1 ∧ iter 129 4706092961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522899218 ↔ P 4706092961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 522899218 ≠ iter k 4706092961 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3546: u = 419 + 3546*512 = 1815971, B = 1045999378, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 1045999378 = 1 ∧ iter 222 9413994401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045999378 ↔ P 9413994401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 3422. -/
theorem cell8_meet : iter 126 1045999378 = iter 126 9413994401 := by
  decide +kernel
/-- Cell 9 at j = 3546: u = 675 + 3546*1024 = 3631779, B = 2091904786, arrivals 150/223. -/
theorem cell9_arrivals :
    iter 150 2091904786 = 1 ∧ iter 223 18827143073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2091904786 ↔ P 18827143073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2091904786 ≠ iter k 18827143073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3546: u = 163 + 3546*2048 = 7262371, B = 4183125778, arrivals 105/167. -/
theorem cell10_arrivals :
    iter 105 4183125778 = 1 ∧ iter 167 37648132001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4183125778 ↔ P 37648132001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4183125778 = iter 166 37648132001 := by
  decide +kernel
/-- Cell 11 at j = 3546: u = 1187 + 3546*4096 = 14525603, B = 8366747410, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8366747410 = 1 ∧ iter 122 75300726689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8366747410 ↔ P 75300726689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 67160972. -/
theorem cell11_meet : iter 45 8366747410 = iter 45 75300726689 := by
  decide +kernel
/-- Cell 12 at j = 3546: u = 7331 + 3546*8192 = 29056163, B = 16736349970, arrivals 226/226. -/
theorem cell12_arrivals :
    iter 226 16736349970 = 1 ∧ iter 226 150627149729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16736349970 ↔ P 150627149729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 46, value 22390811. -/
theorem cell12_meet : iter 46 16736349970 = iter 46 150627149729 := by
  decide +kernel
/-- Cell 13 at j = 3546: u = 3235 + 3546*16384 = 58100899, B = 33466117906, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 33466117906 = 1 ∧ iter 143 301195061153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33466117906 ↔ P 301195061153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 42644. -/
theorem cell13_meet : iter 102 33466117906 = iter 102 301195061153 := by
  decide +kernel
/-- Cell 14 at j = 3546: u = 11427 + 3546*32768 = 116206755, B = 66935090962, arrivals 201/285. -/
theorem cell14_arrivals :
    iter 201 66935090962 = 1 ∧ iter 285 602415818657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66935090962 ↔ P 602415818657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 284, value 2. -/
theorem cell14_meet : iter 284 66935090962 = iter 284 602415818657 := by
  decide +kernel
/-- Cell 16 at j = 3546: u = 27811 + 3546*131072 = 464809123, B = 267730054930, arrivals 165/146. -/
theorem cell16_arrivals :
    iter 165 267730054930 = 1 ∧ iter 146 2409570494369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267730054930 ↔ P 2409570494369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 267730054930 ≠ iter k 2409570494369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3546: u = 224419 + 3546*262144 = 929787043, B = 535557336850, arrivals 93/231. -/
theorem cell17_arrivals :
    iter 93 535557336850 = 1 ∧ iter 231 4820016031649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535557336850 ↔ P 4820016031649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 535557336850 = iter 230 4820016031649 := by
  decide +kernel
/-- Cell 18 at j = 3546: u = 93347 + 3546*524288 = 1859218595, B = 1070909910802, arrivals 178/148. -/
theorem cell18_arrivals :
    iter 178 1070909910802 = 1 ∧ iter 148 9638189197217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070909910802 ↔ P 9638189197217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1070909910802 = iter 177 9638189197217 := by
  decide +kernel
/-- Cell 28 at j = 3546: u = 409824419 + 3546*452984832 = 1606694038691, B = 925455766286098, arrivals 256/332. -/
theorem cell28_arrivals :
    iter 256 925455766286098 = 1 ∧ iter 332 8329101896574881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925455766286098 ↔ P 8329101896574881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 331, value 2. -/
theorem cell28_meet : iter 331 925455766286098 = iter 331 8329101896574881 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3546: [1, 7, 9, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8170642 ≠ iter k 73535777 ∧
    iter k 522899218 ≠ iter k 4706092961 ∧
    iter k 2091904786 ≠ iter k 18827143073 ∧
    iter k 267730054930 ≠ iter k 2409570494369 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3546
