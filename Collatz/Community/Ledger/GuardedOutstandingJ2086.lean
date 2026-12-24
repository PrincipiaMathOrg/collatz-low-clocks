set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2086.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2086, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2086 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2086.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2086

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










/-- Cell 0 at j = 2086: u = 0 + 2086*2 = 4172, B = 2403154, arrivals 153/69. -/
theorem cell0_arrivals :
    iter 153 2403154 = 1 ∧ iter 69 21628385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2403154 ↔ P 21628385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2403154 = iter 152 21628385 := by
  decide +kernel
/-- Cell 1 at j = 2086: u = 1 + 2086*4 = 8345, B = 4806802, arrivals 127/100. -/
theorem cell1_arrivals :
    iter 127 4806802 = 1 ∧ iter 100 43261217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4806802 ↔ P 43261217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4806802 ≠ iter k 43261217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2086: u = 7 + 2086*8 = 16695, B = 9616402, arrivals 55/150. -/
theorem cell2_arrivals :
    iter 55 9616402 = 1 ∧ iter 150 86547617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9616402 ↔ P 86547617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9616402 ≠ iter k 86547617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2086: u = 11 + 2086*16 = 33387, B = 19230994, arrivals 83/156. -/
theorem cell3_arrivals :
    iter 83 19230994 = 1 ∧ iter 156 173078945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19230994 ↔ P 173078945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19230994 ≠ iter k 173078945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2086: u = 19 + 2086*32 = 66771, B = 38460178, arrivals 122/130. -/
theorem cell4_arrivals :
    iter 122 38460178 = 1 ∧ iter 130 346141601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38460178 ↔ P 346141601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 38460178 = iter 129 346141601 := by
  decide +kernel
/-- Cell 5 at j = 2086: u = 3 + 2086*64 = 133507, B = 76900114, arrivals 74/69. -/
theorem cell5_arrivals :
    iter 74 76900114 = 1 ∧ iter 69 692101025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76900114 ↔ P 692101025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76900114 ≠ iter k 692101025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2086: u = 99 + 2086*128 = 267107, B = 153853714, arrivals 154/251. -/
theorem cell6_arrivals :
    iter 154 153853714 = 1 ∧ iter 251 1384683425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153853714 ↔ P 1384683425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 153853714 ≠ iter k 1384683425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2086: u = 35 + 2086*256 = 534051, B = 307613458, arrivals 106/152. -/
theorem cell7_arrivals :
    iter 106 307613458 = 1 ∧ iter 152 2768521121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307613458 ↔ P 2768521121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 151, value 2. -/
theorem cell7_meet : iter 151 307613458 = iter 151 2768521121 := by
  decide +kernel
/-- Cell 8 at j = 2086: u = 419 + 2086*512 = 1068451, B = 615427858, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 615427858 = 1 ∧ iter 126 5538850721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615427858 ↔ P 5538850721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 109, value 497. -/
theorem cell8_meet : iter 109 615427858 = iter 109 5538850721 := by
  decide +kernel
/-- Cell 9 at j = 2086: u = 675 + 2086*1024 = 2136739, B = 1230761746, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1230761746 = 1 ∧ iter 143 11076855713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230761746 ↔ P 11076855713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 50186. -/
theorem cell9_meet : iter 97 1230761746 = iter 97 11076855713 := by
  decide +kernel
/-- Cell 10 at j = 2086: u = 163 + 2086*2048 = 4272291, B = 2460839698, arrivals 163/163. -/
theorem cell10_arrivals :
    iter 163 2460839698 = 1 ∧ iter 163 22147557281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2460839698 ↔ P 22147557281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 154325. -/
theorem cell10_meet : iter 52 2460839698 = iter 52 22147557281 := by
  decide +kernel
/-- Cell 11 at j = 2086: u = 1187 + 2086*4096 = 8545443, B = 4922175250, arrivals 126/164. -/
theorem cell11_arrivals :
    iter 126 4922175250 = 1 ∧ iter 164 44299577249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4922175250 ↔ P 44299577249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 4922175250 = iter 163 44299577249 := by
  decide +kernel
/-- Cell 12 at j = 2086: u = 7331 + 2086*8192 = 17095843, B = 9847205650, arrivals 108/184. -/
theorem cell12_arrivals :
    iter 108 9847205650 = 1 ∧ iter 184 88624850849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9847205650 ↔ P 88624850849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9847205650 = iter 183 88624850849 := by
  decide +kernel
/-- Cell 13 at j = 2086: u = 3235 + 2086*16384 = 34180259, B = 19687829266, arrivals 177/128. -/
theorem cell13_arrivals :
    iter 177 19687829266 = 1 ∧ iter 128 177190463393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19687829266 ↔ P 177190463393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19687829266 ≠ iter k 177190463393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2086: u = 11427 + 2086*32768 = 68365475, B = 39378513682, arrivals 167/251. -/
theorem cell14_arrivals :
    iter 167 39378513682 = 1 ∧ iter 251 354406623137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39378513682 ↔ P 354406623137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 250, value 2. -/
theorem cell14_meet : iter 250 39378513682 = iter 250 354406623137 := by
  decide +kernel
/-- Cell 16 at j = 2086: u = 27811 + 2086*131072 = 273444003, B = 157503745810, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 157503745810 = 1 ∧ iter 150 1417533712289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157503745810 ↔ P 1417533712289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 73996706. -/
theorem cell16_meet : iter 38 157503745810 = iter 38 1417533712289 := by
  decide +kernel
/-- Cell 17 at j = 2086: u = 224419 + 2086*262144 = 547056803, B = 315104718610, arrivals 170/208. -/
theorem cell17_arrivals :
    iter 170 315104718610 = 1 ∧ iter 208 2835942467489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315104718610 ↔ P 2835942467489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 315104718610 = iter 207 2835942467489 := by
  decide +kernel
/-- Cell 18 at j = 2086: u = 93347 + 2086*524288 = 1093758115, B = 630004674322, arrivals 163/133. -/
theorem cell18_arrivals :
    iter 163 630004674322 = 1 ∧ iter 133 5670042068897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630004674322 ↔ P 5670042068897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 630004674322 = iter 162 5670042068897 := by
  decide +kernel
/-- Cell 28 at j = 2086: u = 409824419 + 2086*452984832 = 945336183971, B = 544513641967378, arrivals 195/287. -/
theorem cell28_arrivals :
    iter 195 544513641967378 = 1 ∧ iter 287 4900622777706401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544513641967378 ↔ P 4900622777706401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 544513641967378 = iter 286 4900622777706401 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2086: [1, 2, 3, 5, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4806802 ≠ iter k 43261217 ∧
    iter k 9616402 ≠ iter k 86547617 ∧
    iter k 19230994 ≠ iter k 173078945 ∧
    iter k 76900114 ≠ iter k 692101025 ∧
    iter k 153853714 ≠ iter k 1384683425 ∧
    iter k 19687829266 ≠ iter k 177190463393 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2086
