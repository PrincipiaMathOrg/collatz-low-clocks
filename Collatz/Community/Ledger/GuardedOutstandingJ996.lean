set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 996.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 996, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 996 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 996.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ996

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










/-- Cell 0 at j = 996: u = 0 + 996*2 = 1992, B = 1147474, arrivals 163/125. -/
theorem cell0_arrivals :
    iter 163 1147474 = 1 ∧ iter 125 10327265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147474 ↔ P 10327265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 1147474 = iter 162 10327265 := by
  decide +kernel
/-- Cell 1 at j = 996: u = 1 + 996*4 = 3985, B = 2295442, arrivals 145/126. -/
theorem cell1_arrivals :
    iter 145 2295442 = 1 ∧ iter 126 20658977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2295442 ↔ P 20658977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2295442 ≠ iter k 20658977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 996: u = 7 + 996*8 = 7975, B = 4593682, arrivals 73/92. -/
theorem cell2_arrivals :
    iter 73 4593682 = 1 ∧ iter 92 41343137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4593682 ↔ P 41343137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4593682 ≠ iter k 41343137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 996: u = 11 + 996*16 = 15947, B = 9185554, arrivals 109/128. -/
theorem cell3_arrivals :
    iter 109 9185554 = 1 ∧ iter 128 82669985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9185554 ↔ P 82669985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9185554 ≠ iter k 82669985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 996: u = 19 + 996*32 = 31891, B = 18369298, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 18369298 = 1 ∧ iter 121 165323681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18369298 ↔ P 165323681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 689627. -/
theorem cell4_meet : iter 19 18369298 = iter 19 165323681 := by
  decide +kernel
/-- Cell 5 at j = 996: u = 3 + 996*64 = 63747, B = 36718354, arrivals 214/130. -/
theorem cell5_arrivals :
    iter 214 36718354 = 1 ∧ iter 130 330465185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36718354 ↔ P 330465185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 36718354 = iter 213 330465185 := by
  decide +kernel
/-- Cell 6 at j = 996: u = 99 + 996*128 = 127587, B = 73490194, arrivals 131/85. -/
theorem cell6_arrivals :
    iter 131 73490194 = 1 ∧ iter 85 661411745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73490194 ↔ P 661411745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 73490194 = iter 130 661411745 := by
  decide +kernel
/-- Cell 7 at j = 996: u = 35 + 996*256 = 255011, B = 146886418, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 146886418 = 1 ∧ iter 132 1321977761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146886418 ↔ P 1321977761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14705228. -/
theorem cell7_meet : iter 16 146886418 = iter 16 1321977761 := by
  decide +kernel
/-- Cell 8 at j = 996: u = 419 + 996*512 = 510371, B = 293973778, arrivals 133/79. -/
theorem cell8_arrivals :
    iter 133 293973778 = 1 ∧ iter 79 2645764001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293973778 ↔ P 2645764001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 293973778 = iter 132 2645764001 := by
  decide +kernel
/-- Cell 9 at j = 996: u = 675 + 996*1024 = 1020579, B = 587853586, arrivals 115/161. -/
theorem cell9_arrivals :
    iter 115 587853586 = 1 ∧ iter 161 5290682273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587853586 ↔ P 5290682273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 587853586 = iter 160 5290682273 := by
  decide +kernel
/-- Cell 10 at j = 996: u = 163 + 996*2048 = 2039971, B = 1175023378, arrivals 89/173. -/
theorem cell10_arrivals :
    iter 89 1175023378 = 1 ∧ iter 173 10575210401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175023378 ↔ P 10575210401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 1175023378 = iter 172 10575210401 := by
  decide +kernel
/-- Cell 11 at j = 996: u = 1187 + 996*4096 = 4080803, B = 2350542610, arrivals 193/193. -/
theorem cell11_arrivals :
    iter 193 2350542610 = 1 ∧ iter 193 21154883489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2350542610 ↔ P 21154883489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 20. -/
theorem cell11_meet : iter 187 2350542610 = iter 187 21154883489 := by
  decide +kernel
/-- Cell 12 at j = 996: u = 7331 + 996*8192 = 8166563, B = 4703940370, arrivals 102/194. -/
theorem cell12_arrivals :
    iter 102 4703940370 = 1 ∧ iter 194 42335463329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4703940370 ↔ P 42335463329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 4703940370 = iter 193 42335463329 := by
  decide +kernel
/-- Cell 13 at j = 996: u = 3235 + 996*16384 = 16321699, B = 9401298706, arrivals 298/222. -/
theorem cell13_arrivals :
    iter 298 9401298706 = 1 ∧ iter 222 84611688353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9401298706 ↔ P 84611688353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 297, value 2. -/
theorem cell13_meet : iter 297 9401298706 = iter 297 84611688353 := by
  decide +kernel
/-- Cell 14 at j = 996: u = 11427 + 996*32768 = 32648355, B = 18805452562, arrivals 158/166. -/
theorem cell14_arrivals :
    iter 158 18805452562 = 1 ∧ iter 166 169249073057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18805452562 ↔ P 169249073057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 18805452562 = iter 165 169249073057 := by
  decide +kernel
/-- Cell 16 at j = 996: u = 27811 + 996*131072 = 130575523, B = 75211501330, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 75211501330 = 1 ∧ iter 141 676903511969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75211501330 ↔ P 676903511969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 538472. -/
theorem cell16_meet : iter 90 75211501330 = iter 90 676903511969 := by
  decide +kernel
/-- Cell 17 at j = 996: u = 224419 + 996*262144 = 261319843, B = 150520229650, arrivals 180/169. -/
theorem cell17_arrivals :
    iter 180 150520229650 = 1 ∧ iter 169 1354682066849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150520229650 ↔ P 1354682066849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 150520229650 ≠ iter k 1354682066849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 996: u = 93347 + 996*524288 = 522284195, B = 300835696402, arrivals 181/227. -/
theorem cell18_arrivals :
    iter 181 300835696402 = 1 ∧ iter 227 2707521267617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300835696402 ↔ P 2707521267617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 300835696402 = iter 226 2707521267617 := by
  decide +kernel
/-- Cell 28 at j = 996: u = 409824419 + 996*452984832 = 451582717091, B = 260111645044498, arrivals 178/232. -/
theorem cell28_arrivals :
    iter 178 260111645044498 = 1 ∧ iter 232 2341004805400481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260111645044498 ↔ P 2341004805400481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 260111645044498 = iter 231 2341004805400481 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 996: [1, 2, 3, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2295442 ≠ iter k 20658977 ∧
    iter k 4593682 ≠ iter k 41343137 ∧
    iter k 9185554 ≠ iter k 82669985 ∧
    iter k 150520229650 ≠ iter k 1354682066849 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ996
