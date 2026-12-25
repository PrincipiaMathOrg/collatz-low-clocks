set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2339.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2339, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2339 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2339.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2339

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










/-- Cell 0 at j = 2339: u = 0 + 2339*2 = 4678, B = 2694610, arrivals 150/280. -/
theorem cell0_arrivals :
    iter 150 2694610 = 1 ∧ iter 280 24251489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2694610 ↔ P 24251489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 279, value 2. -/
theorem cell0_meet : iter 279 2694610 = iter 279 24251489 := by
  decide +kernel
/-- Cell 1 at j = 2339: u = 1 + 2339*4 = 9357, B = 5389714, arrivals 146/86. -/
theorem cell1_arrivals :
    iter 146 5389714 = 1 ∧ iter 86 48507425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5389714 ↔ P 48507425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 5389714 = iter 145 48507425 := by
  decide +kernel
/-- Cell 2 at j = 2339: u = 7 + 2339*8 = 18719, B = 10782226, arrivals 87/79. -/
theorem cell2_arrivals :
    iter 87 10782226 = 1 ∧ iter 79 97040033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10782226 ↔ P 97040033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 2. -/
theorem cell2_meet : iter 86 10782226 = iter 86 97040033 := by
  decide +kernel
/-- Cell 3 at j = 2339: u = 11 + 2339*16 = 37435, B = 21562642, arrivals 153/126. -/
theorem cell3_arrivals :
    iter 153 21562642 = 1 ∧ iter 126 194063777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21562642 ↔ P 194063777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21562642 ≠ iter k 194063777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2339: u = 19 + 2339*32 = 74867, B = 43123474, arrivals 165/173. -/
theorem cell4_arrivals :
    iter 165 43123474 = 1 ∧ iter 173 388111265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43123474 ↔ P 388111265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 43123474 = iter 172 388111265 := by
  decide +kernel
/-- Cell 5 at j = 2339: u = 3 + 2339*64 = 149699, B = 86226706, arrivals 66/128. -/
theorem cell5_arrivals :
    iter 66 86226706 = 1 ∧ iter 128 776040353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86226706 ↔ P 776040353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 86226706 = iter 127 776040353 := by
  decide +kernel
/-- Cell 6 at j = 2339: u = 99 + 2339*128 = 299491, B = 172506898, arrivals 167/129. -/
theorem cell6_arrivals :
    iter 167 172506898 = 1 ∧ iter 129 1552562081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172506898 ↔ P 1552562081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 172506898 = iter 166 1552562081 := by
  decide +kernel
/-- Cell 7 at j = 2339: u = 35 + 2339*256 = 598819, B = 344919826, arrivals 103/92. -/
theorem cell7_arrivals :
    iter 103 344919826 = 1 ∧ iter 92 3104278433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344919826 ↔ P 3104278433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 344919826 ≠ iter k 3104278433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2339: u = 419 + 2339*512 = 1197987, B = 690040594, arrivals 93/158. -/
theorem cell8_arrivals :
    iter 93 690040594 = 1 ∧ iter 158 6210365345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690040594 ↔ P 6210365345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 690040594 ≠ iter k 6210365345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2339: u = 675 + 2339*1024 = 2395811, B = 1379987218, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1379987218 = 1 ∧ iter 132 12419884961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1379987218 ↔ P 12419884961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 91172. -/
theorem cell9_meet : iter 44 1379987218 = iter 44 12419884961 := by
  decide +kernel
/-- Cell 10 at j = 2339: u = 163 + 2339*2048 = 4790435, B = 2759290642, arrivals 106/155. -/
theorem cell10_arrivals :
    iter 106 2759290642 = 1 ∧ iter 155 24833615777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2759290642 ↔ P 24833615777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2759290642 ≠ iter k 24833615777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2339: u = 1187 + 2339*4096 = 9581731, B = 5519077138, arrivals 188/156. -/
theorem cell11_arrivals :
    iter 188 5519077138 = 1 ∧ iter 156 49671694241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5519077138 ↔ P 49671694241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5519077138 = iter 187 49671694241 := by
  decide +kernel
/-- Cell 12 at j = 2339: u = 7331 + 2339*8192 = 19168419, B = 11041009426, arrivals 173/200. -/
theorem cell12_arrivals :
    iter 173 11041009426 = 1 ∧ iter 200 99369084833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11041009426 ↔ P 99369084833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11041009426 ≠ iter k 99369084833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2339: u = 3235 + 2339*16384 = 38325411, B = 22075436818, arrivals 174/201. -/
theorem cell13_arrivals :
    iter 174 22075436818 = 1 ∧ iter 201 198678931361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22075436818 ↔ P 198678931361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22075436818 ≠ iter k 198678931361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2339: u = 11427 + 2339*32768 = 76655779, B = 44153728786, arrivals 259/164. -/
theorem cell14_arrivals :
    iter 259 44153728786 = 1 ∧ iter 164 397383559073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44153728786 ↔ P 397383559073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44153728786 ≠ iter k 397383559073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2339: u = 27811 + 2339*131072 = 306605219, B = 176604606226, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 176604606226 = 1 ∧ iter 161 1589441456033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176604606226 ↔ P 1589441456033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 524455283. -/
theorem cell16_meet : iter 29 176604606226 = iter 29 1589441456033 := by
  decide +kernel
/-- Cell 17 at j = 2339: u = 224419 + 2339*262144 = 613379235, B = 353306439442, arrivals 205/178. -/
theorem cell17_arrivals :
    iter 205 353306439442 = 1 ∧ iter 178 3179757954977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353306439442 ↔ P 3179757954977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 353306439442 ≠ iter k 3179757954977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2339: u = 93347 + 2339*524288 = 1226402979, B = 706408115986, arrivals 141/225. -/
theorem cell18_arrivals :
    iter 141 706408115986 = 1 ∧ iter 225 6357673043873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706408115986 ↔ P 6357673043873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 706408115986 = iter 224 6357673043873 := by
  decide +kernel
/-- Cell 28 at j = 2339: u = 409824419 + 2339*452984832 = 1059941346467, B = 610526215565074, arrivals 184/203. -/
theorem cell28_arrivals :
    iter 184 610526215565074 = 1 ∧ iter 203 5494735940085665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610526215565074 ↔ P 5494735940085665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 610526215565074 ≠ iter k 5494735940085665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2339: [3, 7, 8, 10, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21562642 ≠ iter k 194063777 ∧
    iter k 344919826 ≠ iter k 3104278433 ∧
    iter k 690040594 ≠ iter k 6210365345 ∧
    iter k 2759290642 ≠ iter k 24833615777 ∧
    iter k 11041009426 ≠ iter k 99369084833 ∧
    iter k 22075436818 ≠ iter k 198678931361 ∧
    iter k 44153728786 ≠ iter k 397383559073 ∧
    iter k 353306439442 ≠ iter k 3179757954977 ∧
    iter k 610526215565074 ≠ iter k 5494735940085665 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2339
