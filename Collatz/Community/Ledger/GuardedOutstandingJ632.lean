set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 632.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 632, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 632 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 632.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ632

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










/-- Cell 0 at j = 632: u = 0 + 632*2 = 1264, B = 728146, arrivals 64/64. -/
theorem cell0_arrivals :
    iter 64 728146 = 1 ∧ iter 64 6553313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728146 ↔ P 6553313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 5474. -/
theorem cell0_meet : iter 34 728146 = iter 34 6553313 := by
  decide +kernel
/-- Cell 1 at j = 632: u = 1 + 632*4 = 2529, B = 1456786, arrivals 114/119. -/
theorem cell1_arrivals :
    iter 114 1456786 = 1 ∧ iter 119 13111073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1456786 ↔ P 13111073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1456786 ≠ iter k 13111073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 632: u = 7 + 632*8 = 5063, B = 2916370, arrivals 120/115. -/
theorem cell2_arrivals :
    iter 120 2916370 = 1 ∧ iter 115 26247329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2916370 ↔ P 26247329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2916370 ≠ iter k 26247329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 632: u = 11 + 632*16 = 10123, B = 5830930, arrivals 186/116. -/
theorem cell3_arrivals :
    iter 186 5830930 = 1 ∧ iter 116 52478369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5830930 ↔ P 52478369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 5830930 = iter 185 52478369 := by
  decide +kernel
/-- Cell 4 at j = 632: u = 19 + 632*32 = 20243, B = 11660050, arrivals 187/68. -/
theorem cell4_arrivals :
    iter 187 11660050 = 1 ∧ iter 68 104940449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11660050 ↔ P 104940449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11660050 ≠ iter k 104940449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 632: u = 3 + 632*64 = 40451, B = 23299858, arrivals 104/118. -/
theorem cell5_arrivals :
    iter 104 23299858 = 1 ∧ iter 118 209698721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23299858 ↔ P 209698721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 23299858 = iter 117 209698721 := by
  decide +kernel
/-- Cell 6 at j = 632: u = 99 + 632*128 = 80995, B = 46653202, arrivals 162/189. -/
theorem cell6_arrivals :
    iter 162 46653202 = 1 ∧ iter 189 419878817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46653202 ↔ P 419878817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 46653202 ≠ iter k 419878817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 632: u = 35 + 632*256 = 161827, B = 93212434, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 93212434 = 1 ∧ iter 120 838911905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93212434 ↔ P 838911905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9331769. -/
theorem cell7_meet : iter 16 93212434 = iter 16 838911905 := by
  decide +kernel
/-- Cell 8 at j = 632: u = 419 + 632*512 = 324003, B = 186625810, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 186625810 = 1 ∧ iter 164 1679632289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186625810 ↔ P 1679632289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 14012741. -/
theorem cell8_meet : iter 18 186625810 = iter 18 1679632289 := by
  decide +kernel
/-- Cell 9 at j = 632: u = 675 + 632*1024 = 647843, B = 373157650, arrivals 146/154. -/
theorem cell9_arrivals :
    iter 146 373157650 = 1 ∧ iter 154 3358418849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373157650 ↔ P 3358418849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 373157650 = iter 153 3358418849 := by
  decide +kernel
/-- Cell 10 at j = 632: u = 163 + 632*2048 = 1294499, B = 745631506, arrivals 147/296. -/
theorem cell10_arrivals :
    iter 147 745631506 = 1 ∧ iter 296 6710683553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745631506 ↔ P 6710683553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 745631506 ≠ iter k 6710683553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 632: u = 1187 + 632*4096 = 2589859, B = 1491758866, arrivals 124/167. -/
theorem cell11_arrivals :
    iter 124 1491758866 = 1 ∧ iter 167 13425829793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1491758866 ↔ P 13425829793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1491758866 ≠ iter k 13425829793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 632: u = 7331 + 632*8192 = 5184675, B = 2986372882, arrivals 103/157. -/
theorem cell12_arrivals :
    iter 103 2986372882 = 1 ∧ iter 157 26877355937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2986372882 ↔ P 26877355937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 2986372882 = iter 156 26877355937 := by
  decide +kernel
/-- Cell 13 at j = 632: u = 3235 + 632*16384 = 10357923, B = 5966163730, arrivals 112/245. -/
theorem cell13_arrivals :
    iter 112 5966163730 = 1 ∧ iter 245 53695473569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5966163730 ↔ P 53695473569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5966163730 ≠ iter k 53695473569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 632: u = 11427 + 632*32768 = 20720803, B = 11935182610, arrivals 113/113. -/
theorem cell14_arrivals :
    iter 113 11935182610 = 1 ∧ iter 113 107416643489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11935182610 ↔ P 107416643489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 82, value 371. -/
theorem cell14_meet : iter 82 11935182610 = iter 82 107416643489 := by
  decide +kernel
/-- Cell 16 at j = 632: u = 27811 + 632*131072 = 82865315, B = 47730421522, arrivals 80/191. -/
theorem cell16_arrivals :
    iter 80 47730421522 = 1 ∧ iter 191 429573793697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47730421522 ↔ P 429573793697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 47730421522 ≠ iter k 429573793697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 632: u = 224419 + 632*262144 = 165899427, B = 95558070034, arrivals 108/200. -/
theorem cell17_arrivals :
    iter 108 95558070034 = 1 ∧ iter 200 860022630305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95558070034 ↔ P 860022630305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 95558070034 = iter 199 860022630305 := by
  decide +kernel
/-- Cell 18 at j = 632: u = 93347 + 632*524288 = 331443363, B = 190911377170, arrivals 155/163. -/
theorem cell18_arrivals :
    iter 155 190911377170 = 1 ∧ iter 163 1718202394529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190911377170 ↔ P 1718202394529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 190911377170 = iter 162 1718202394529 := by
  decide +kernel
/-- Cell 28 at j = 632: u = 409824419 + 632*452984832 = 286696238243, B = 165137033228050, arrivals 206/347. -/
theorem cell28_arrivals :
    iter 206 165137033228050 = 1 ∧ iter 347 1486233299052449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165137033228050 ↔ P 1486233299052449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 165137033228050 ≠ iter k 1486233299052449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 632: [1, 2, 4, 6, 10, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1456786 ≠ iter k 13111073 ∧
    iter k 2916370 ≠ iter k 26247329 ∧
    iter k 11660050 ≠ iter k 104940449 ∧
    iter k 46653202 ≠ iter k 419878817 ∧
    iter k 745631506 ≠ iter k 6710683553 ∧
    iter k 1491758866 ≠ iter k 13425829793 ∧
    iter k 5966163730 ≠ iter k 53695473569 ∧
    iter k 47730421522 ≠ iter k 429573793697 ∧
    iter k 165137033228050 ≠ iter k 1486233299052449 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ632
