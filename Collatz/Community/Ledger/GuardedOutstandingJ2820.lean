set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2820.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2820, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2820 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2820.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2820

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










/-- Cell 0 at j = 2820: u = 0 + 2820*2 = 5640, B = 3248722, arrivals 98/155. -/
theorem cell0_arrivals :
    iter 98 3248722 = 1 ∧ iter 155 29238497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3248722 ↔ P 29238497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3248722 ≠ iter k 29238497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2820: u = 1 + 2820*4 = 11281, B = 6497938, arrivals 72/137. -/
theorem cell1_arrivals :
    iter 72 6497938 = 1 ∧ iter 137 58481441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6497938 ↔ P 58481441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6497938 ≠ iter k 58481441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2820: u = 7 + 2820*8 = 22567, B = 12998674, arrivals 119/138. -/
theorem cell2_arrivals :
    iter 119 12998674 = 1 ∧ iter 138 116988065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12998674 ↔ P 116988065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12998674 ≠ iter k 116988065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2820: u = 11 + 2820*16 = 45131, B = 25995538, arrivals 150/166. -/
theorem cell3_arrivals :
    iter 150 25995538 = 1 ∧ iter 166 233959841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25995538 ↔ P 233959841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 25995538 = iter 165 233959841 := by
  decide +kernel
/-- Cell 4 at j = 2820: u = 19 + 2820*32 = 90259, B = 51989266, arrivals 121/102. -/
theorem cell4_arrivals :
    iter 121 51989266 = 1 ∧ iter 102 467903393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51989266 ↔ P 467903393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51989266 ≠ iter k 467903393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2820: u = 3 + 2820*64 = 180483, B = 103958290, arrivals 206/103. -/
theorem cell5_arrivals :
    iter 206 103958290 = 1 ∧ iter 103 935624609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103958290 ↔ P 935624609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103958290 ≠ iter k 935624609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2820: u = 99 + 2820*128 = 361059, B = 207970066, arrivals 142/77. -/
theorem cell6_arrivals :
    iter 142 207970066 = 1 ∧ iter 77 1871730593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207970066 ↔ P 1871730593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 207970066 ≠ iter k 1871730593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2820: u = 35 + 2820*256 = 721955, B = 415846162, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 415846162 = 1 ∧ iter 108 3742615457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415846162 ↔ P 3742615457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41631572. -/
theorem cell7_meet : iter 16 415846162 = iter 16 3742615457 := by
  decide +kernel
/-- Cell 8 at j = 2820: u = 419 + 2820*512 = 1444259, B = 831893266, arrivals 125/109. -/
theorem cell8_arrivals :
    iter 125 831893266 = 1 ∧ iter 109 7487039393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831893266 ↔ P 7487039393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 124, value 2. -/
theorem cell8_meet : iter 124 831893266 = iter 124 7487039393 := by
  decide +kernel
/-- Cell 9 at j = 2820: u = 675 + 2820*1024 = 2888355, B = 1663692562, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1663692562 = 1 ∧ iter 126 14973233057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1663692562 ↔ P 14973233057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 84, value 28235. -/
theorem cell9_meet : iter 84 1663692562 = iter 84 14973233057 := by
  decide +kernel
/-- Cell 10 at j = 2820: u = 163 + 2820*2048 = 5775523, B = 3326701330, arrivals 249/141. -/
theorem cell10_arrivals :
    iter 249 3326701330 = 1 ∧ iter 141 29940311969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3326701330 ↔ P 29940311969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3326701330 = iter 248 29940311969 := by
  decide +kernel
/-- Cell 11 at j = 2820: u = 1187 + 2820*4096 = 11551907, B = 6653898514, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6653898514 = 1 ∧ iter 158 59885086625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6653898514 ↔ P 59885086625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 237117638. -/
theorem cell11_meet : iter 27 6653898514 = iter 27 59885086625 := by
  decide +kernel
/-- Cell 12 at j = 2820: u = 7331 + 2820*8192 = 23108771, B = 13310652178, arrivals 113/143. -/
theorem cell12_arrivals :
    iter 113 13310652178 = 1 ∧ iter 143 119795869601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13310652178 ↔ P 119795869601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 13310652178 = iter 142 119795869601 := by
  decide +kernel
/-- Cell 13 at j = 2820: u = 3235 + 2820*16384 = 46206115, B = 26614722322, arrivals 214/214. -/
theorem cell13_arrivals :
    iter 214 26614722322 = 1 ∧ iter 214 239532500897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26614722322 ↔ P 239532500897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 168801851. -/
theorem cell13_meet : iter 39 26614722322 = iter 39 239532500897 := by
  decide +kernel
/-- Cell 14 at j = 2820: u = 11427 + 2820*32768 = 92417187, B = 53232299794, arrivals 145/169. -/
theorem cell14_arrivals :
    iter 145 53232299794 = 1 ∧ iter 169 479090698145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53232299794 ↔ P 479090698145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 53232299794 = iter 168 479090698145 := by
  decide +kernel
/-- Cell 16 at j = 2820: u = 27811 + 2820*131072 = 369650851, B = 212918890258, arrivals 209/133. -/
theorem cell16_arrivals :
    iter 209 212918890258 = 1 ∧ iter 133 1916270012321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212918890258 ↔ P 1916270012321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 212918890258 = iter 208 1916270012321 := by
  decide +kernel
/-- Cell 17 at j = 2820: u = 224419 + 2820*262144 = 739470499, B = 425935007506, arrivals 118/99. -/
theorem cell17_arrivals :
    iter 118 425935007506 = 1 ∧ iter 99 3833415067553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425935007506 ↔ P 3833415067553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 425935007506 ≠ iter k 3833415067553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2820: u = 93347 + 2820*524288 = 1478585507, B = 851665252114, arrivals 192/119. -/
theorem cell18_arrivals :
    iter 192 851665252114 = 1 ∧ iter 119 7664987269025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851665252114 ↔ P 7664987269025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 851665252114 ≠ iter k 7664987269025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2820: u = 409824419 + 2820*452984832 = 1277827050659, B = 736028381179666, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 736028381179666 = 1 ∧ iter 186 6624255430616993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736028381179666 ↔ P 6624255430616993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 41588907914. -/
theorem cell28_meet : iter 68 736028381179666 = iter 68 6624255430616993 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2820: [0, 1, 2, 4, 5, 6, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3248722 ≠ iter k 29238497 ∧
    iter k 6497938 ≠ iter k 58481441 ∧
    iter k 12998674 ≠ iter k 116988065 ∧
    iter k 51989266 ≠ iter k 467903393 ∧
    iter k 103958290 ≠ iter k 935624609 ∧
    iter k 207970066 ≠ iter k 1871730593 ∧
    iter k 425935007506 ≠ iter k 3833415067553 ∧
    iter k 851665252114 ≠ iter k 7664987269025 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2820
