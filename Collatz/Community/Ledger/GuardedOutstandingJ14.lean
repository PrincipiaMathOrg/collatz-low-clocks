set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 14.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 14, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 14 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 14.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ14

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







/-- Cell 0 at j = 14: u = 0 + 14*2 = 28, B = 16210, arrivals 49/160. -/
theorem cell0_arrivals :
    iter 49 16210 = 1 ∧ iter 160 145889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16210 ↔ P 145889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 16210 ≠ iter k 145889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 14: u = 1 + 14*4 = 57, B = 32914, arrivals 169/77. -/
theorem cell1_arrivals :
    iter 169 32914 = 1 ∧ iter 77 296225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32914 ↔ P 296225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 32914 = iter 168 296225 := by
  decide +kernel
/-- Cell 2 at j = 14: u = 7 + 14*8 = 119, B = 68626, arrivals 113/78. -/
theorem cell2_arrivals :
    iter 113 68626 = 1 ∧ iter 78 617633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68626 ↔ P 617633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 68626 ≠ iter k 617633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 14: u = 11 + 14*16 = 235, B = 135442, arrivals 133/114. -/
theorem cell3_arrivals :
    iter 133 135442 = 1 ∧ iter 114 1218977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135442 ↔ P 1218977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 135442 ≠ iter k 1218977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 14: u = 19 + 14*32 = 467, B = 269074, arrivals 77/115. -/
theorem cell4_arrivals :
    iter 77 269074 = 1 ∧ iter 115 2421665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269074 ↔ P 2421665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 269074 = iter 114 2421665 := by
  decide +kernel
/-- Cell 5 at j = 14: u = 3 + 14*64 = 899, B = 517906, arrivals 81/89. -/
theorem cell5_arrivals :
    iter 81 517906 = 1 ∧ iter 89 4661153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517906 ↔ P 4661153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 2. -/
theorem cell5_meet : iter 88 517906 = iter 88 4661153 := by
  decide +kernel
/-- Cell 6 at j = 14: u = 99 + 14*128 = 1891, B = 1089298, arrivals 82/79. -/
theorem cell6_arrivals :
    iter 82 1089298 = 1 ∧ iter 79 9803681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089298 ↔ P 9803681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 1089298 ≠ iter k 9803681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 14: u = 35 + 14*256 = 3619, B = 2084626, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 2084626 = 1 ∧ iter 75 18761633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2084626 ↔ P 18761633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 66035. -/
theorem cell7_meet : iter 24 2084626 = iter 24 18761633 := by
  decide +kernel
/-- Cell 8 at j = 14: u = 419 + 14*512 = 7587, B = 4370194, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 4370194 = 1 ∧ iter 100 39331745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4370194 ↔ P 39331745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 492203. -/
theorem cell8_meet : iter 19 4370194 = iter 19 39331745 := by
  decide +kernel
/-- Cell 9 at j = 14: u = 675 + 14*1024 = 15011, B = 8646418, arrivals 150/131. -/
theorem cell9_arrivals :
    iter 150 8646418 = 1 ∧ iter 131 77817761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8646418 ↔ P 77817761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 8646418 ≠ iter k 77817761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 14: u = 163 + 14*2048 = 28835, B = 16609042, arrivals 59/216. -/
theorem cell10_arrivals :
    iter 59 16609042 = 1 ∧ iter 216 149481377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16609042 ↔ P 149481377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 16609042 ≠ iter k 149481377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 14: u = 1187 + 14*4096 = 58531, B = 33713938, arrivals 90/179. -/
theorem cell11_arrivals :
    iter 90 33713938 = 1 ∧ iter 179 303425441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33713938 ↔ P 303425441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 33713938 ≠ iter k 303425441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 14: u = 7331 + 14*8192 = 122019, B = 70283026, arrivals 123/142. -/
theorem cell12_arrivals :
    iter 123 70283026 = 1 ∧ iter 142 632547233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70283026 ↔ P 632547233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 70283026 ≠ iter k 632547233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 14: u = 3235 + 14*16384 = 232611, B = 133984018, arrivals 173/154. -/
theorem cell13_arrivals :
    iter 173 133984018 = 1 ∧ iter 154 1205856161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133984018 ↔ P 1205856161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 133984018 ≠ iter k 1205856161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 14: u = 11427 + 14*32768 = 470179, B = 270823186, arrivals 136/163. -/
theorem cell14_arrivals :
    iter 136 270823186 = 1 ∧ iter 163 2437408673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270823186 ↔ P 2437408673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 270823186 ≠ iter k 2437408673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 14: u = 27811 + 14*131072 = 1862819, B = 1072983826, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 1072983826 = 1 ∧ iter 100 9656854433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072983826 ↔ P 9656854433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 38. -/
theorem cell16_meet : iter 85 1072983826 = iter 85 9656854433 := by
  decide +kernel
/-- Cell 17 at j = 14: u = 224419 + 14*262144 = 3894435, B = 2243194642, arrivals 71/185. -/
theorem cell17_arrivals :
    iter 71 2243194642 = 1 ∧ iter 185 20188751777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2243194642 ↔ P 20188751777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 2243194642 = iter 184 20188751777 := by
  decide +kernel
/-- Cell 18 at j = 14: u = 93347 + 14*524288 = 7433379, B = 4281626386, arrivals 151/132. -/
theorem cell18_arrivals :
    iter 151 4281626386 = 1 ∧ iter 132 38534637473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4281626386 ↔ P 38534637473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 4281626386 ≠ iter k 38534637473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 14: u = 409824419 + 14*452984832 = 6751612067, B = 3888928550674, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 3888928550674 = 1 ∧ iter 199 35000356956065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3888928550674 ↔ P 35000356956065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 440975. -/
theorem cell28_meet : iter 115 3888928550674 = iter 115 35000356956065 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 14: [0, 2, 3, 6, 9, 10, 11, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16210 ≠ iter k 145889 ∧
    iter k 68626 ≠ iter k 617633 ∧
    iter k 135442 ≠ iter k 1218977 ∧
    iter k 1089298 ≠ iter k 9803681 ∧
    iter k 8646418 ≠ iter k 77817761 ∧
    iter k 16609042 ≠ iter k 149481377 ∧
    iter k 33713938 ≠ iter k 303425441 ∧
    iter k 70283026 ≠ iter k 632547233 ∧
    iter k 133984018 ≠ iter k 1205856161 ∧
    iter k 270823186 ≠ iter k 2437408673 ∧
    iter k 4281626386 ≠ iter k 38534637473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ14
