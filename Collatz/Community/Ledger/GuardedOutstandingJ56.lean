set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 56.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 56, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 56 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 56.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ56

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










/-- Cell 0 at j = 56: u = 0 + 56*2 = 112, B = 64594, arrivals 70/67. -/
theorem cell0_arrivals :
    iter 70 64594 = 1 ∧ iter 67 581345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64594 ↔ P 581345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 64594 ≠ iter k 581345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 56: u = 1 + 56*4 = 225, B = 129682, arrivals 87/125. -/
theorem cell1_arrivals :
    iter 87 129682 = 1 ∧ iter 125 1167137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129682 ↔ P 1167137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 129682 = iter 124 1167137 := by
  decide +kernel
/-- Cell 2 at j = 56: u = 7 + 56*8 = 455, B = 262162, arrivals 69/172. -/
theorem cell2_arrivals :
    iter 69 262162 = 1 ∧ iter 172 2359457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262162 ↔ P 2359457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 262162 ≠ iter k 2359457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 56: u = 11 + 56*16 = 907, B = 522514, arrivals 103/89. -/
theorem cell3_arrivals :
    iter 103 522514 = 1 ∧ iter 89 4702625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522514 ↔ P 4702625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 522514 = iter 102 4702625 := by
  decide +kernel
/-- Cell 4 at j = 56: u = 19 + 56*32 = 1811, B = 1043218, arrivals 71/71. -/
theorem cell4_arrivals :
    iter 71 1043218 = 1 ∧ iter 71 9388961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043218 ↔ P 9388961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 94103. -/
theorem cell4_meet : iter 32 1043218 = iter 32 9388961 := by
  decide +kernel
/-- Cell 5 at j = 56: u = 3 + 56*64 = 3587, B = 2066194, arrivals 110/75. -/
theorem cell5_arrivals :
    iter 110 2066194 = 1 ∧ iter 75 18595745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2066194 ↔ P 18595745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2066194 ≠ iter k 18595745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 56: u = 99 + 56*128 = 7267, B = 4185874, arrivals 92/73. -/
theorem cell6_arrivals :
    iter 92 4185874 = 1 ∧ iter 73 37672865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4185874 ↔ P 37672865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 4185874 ≠ iter k 37672865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 56: u = 35 + 56*256 = 14371, B = 8277778, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 8277778 = 1 ∧ iter 112 74500001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8277778 ↔ P 74500001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 828713. -/
theorem cell7_meet : iter 16 8277778 = iter 16 74500001 := by
  decide +kernel
/-- Cell 8 at j = 56: u = 419 + 56*512 = 29091, B = 16756498, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 16756498 = 1 ∧ iter 113 150808481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16756498 ↔ P 150808481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1258157. -/
theorem cell8_meet : iter 18 16756498 = iter 18 150808481 := by
  decide +kernel
/-- Cell 9 at j = 56: u = 675 + 56*1024 = 58019, B = 33419026, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 33419026 = 1 ∧ iter 122 300771233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33419026 ↔ P 300771233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 35327. -/
theorem cell9_meet : iter 40 33419026 = iter 40 300771233 := by
  decide +kernel
/-- Cell 10 at j = 56: u = 163 + 56*2048 = 114851, B = 66154258, arrivals 77/180. -/
theorem cell10_arrivals :
    iter 77 66154258 = 1 ∧ iter 180 595388321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66154258 ↔ P 595388321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 66154258 ≠ iter k 595388321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 56: u = 1187 + 56*4096 = 230563, B = 132804370, arrivals 111/97. -/
theorem cell11_arrivals :
    iter 111 132804370 = 1 ∧ iter 97 1195239329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132804370 ↔ P 1195239329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 110, value 2. -/
theorem cell11_meet : iter 110 132804370 = iter 110 1195239329 := by
  decide +kernel
/-- Cell 12 at j = 56: u = 7331 + 56*8192 = 466083, B = 268463890, arrivals 79/193. -/
theorem cell12_arrivals :
    iter 79 268463890 = 1 ∧ iter 193 2416175009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268463890 ↔ P 2416175009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 268463890 = iter 192 2416175009 := by
  decide +kernel
/-- Cell 13 at j = 56: u = 3235 + 56*16384 = 920739, B = 530345746, arrivals 175/175. -/
theorem cell13_arrivals :
    iter 175 530345746 = 1 ∧ iter 175 4773111713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530345746 ↔ P 4773111713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 93, value 12818. -/
theorem cell13_meet : iter 93 530345746 = iter 93 4773111713 := by
  decide +kernel
/-- Cell 14 at j = 56: u = 11427 + 56*32768 = 1846435, B = 1063546642, arrivals 157/100. -/
theorem cell14_arrivals :
    iter 157 1063546642 = 1 ∧ iter 100 9571919777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063546642 ↔ P 9571919777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1063546642 ≠ iter k 9571919777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 56: u = 27811 + 56*131072 = 7367843, B = 4243877650, arrivals 102/186. -/
theorem cell16_arrivals :
    iter 102 4243877650 = 1 ∧ iter 186 38194898849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4243877650 ↔ P 38194898849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 4243877650 = iter 185 38194898849 := by
  decide +kernel
/-- Cell 17 at j = 56: u = 224419 + 56*262144 = 14904483, B = 8584982290, arrivals 160/266. -/
theorem cell17_arrivals :
    iter 160 8584982290 = 1 ∧ iter 266 77264840609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8584982290 ↔ P 77264840609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 8584982290 = iter 265 77264840609 := by
  decide +kernel
/-- Cell 18 at j = 56: u = 93347 + 56*524288 = 29453475, B = 16965201682, arrivals 104/207. -/
theorem cell18_arrivals :
    iter 104 16965201682 = 1 ∧ iter 207 152686815137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16965201682 ↔ P 152686815137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 16965201682 ≠ iter k 152686815137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 56: u = 409824419 + 56*452984832 = 25776975011, B = 14847537606418, arrivals 258/174. -/
theorem cell28_arrivals :
    iter 258 14847537606418 = 1 ∧ iter 174 133627838457761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14847537606418 ↔ P 133627838457761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 14847537606418 = iter 257 133627838457761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 56: [0, 2, 5, 6, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 64594 ≠ iter k 581345 ∧
    iter k 262162 ≠ iter k 2359457 ∧
    iter k 2066194 ≠ iter k 18595745 ∧
    iter k 4185874 ≠ iter k 37672865 ∧
    iter k 66154258 ≠ iter k 595388321 ∧
    iter k 1063546642 ≠ iter k 9571919777 ∧
    iter k 16965201682 ≠ iter k 152686815137 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ56
