set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3952.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3952, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3952 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3952.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3952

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










/-- Cell 0 at j = 3952: u = 0 + 3952*2 = 7904, B = 4552786, arrivals 57/89. -/
theorem cell0_arrivals :
    iter 57 4552786 = 1 ∧ iter 89 40975073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4552786 ↔ P 40975073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 4552786 = iter 88 40975073 := by
  decide +kernel
/-- Cell 1 at j = 3952: u = 1 + 3952*4 = 15809, B = 9106066, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9106066 = 1 ∧ iter 90 81954593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9106066 ↔ P 81954593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 6761. -/
theorem cell1_meet : iter 31 9106066 = iter 31 81954593 := by
  decide +kernel
/-- Cell 2 at j = 3952: u = 7 + 3952*8 = 31623, B = 18214930, arrivals 75/75. -/
theorem cell2_arrivals :
    iter 75 18214930 = 1 ∧ iter 75 163934369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18214930 ↔ P 163934369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 13709. -/
theorem cell2_meet : iter 50 18214930 = iter 50 163934369 := by
  decide +kernel
/-- Cell 3 at j = 3952: u = 11 + 3952*16 = 63243, B = 36428050, arrivals 122/187. -/
theorem cell3_arrivals :
    iter 122 36428050 = 1 ∧ iter 187 327852449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36428050 ↔ P 327852449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36428050 ≠ iter k 327852449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3952: u = 19 + 3952*32 = 126483, B = 72854290, arrivals 93/150. -/
theorem cell4_arrivals :
    iter 93 72854290 = 1 ∧ iter 150 655688609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72854290 ↔ P 655688609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72854290 ≠ iter k 655688609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3952: u = 3 + 3952*64 = 252931, B = 145688338, arrivals 78/162. -/
theorem cell5_arrivals :
    iter 78 145688338 = 1 ∧ iter 162 1311195041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145688338 ↔ P 1311195041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 145688338 = iter 161 1311195041 := by
  decide +kernel
/-- Cell 6 at j = 3952: u = 99 + 3952*128 = 505955, B = 291430162, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 291430162 = 1 ∧ iter 163 2622871457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291430162 ↔ P 2622871457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 197606. -/
theorem cell6_meet : iter 66 291430162 = iter 66 2622871457 := by
  decide +kernel
/-- Cell 7 at j = 3952: u = 35 + 3952*256 = 1011747, B = 582766354, arrivals 64/64. -/
theorem cell7_arrivals :
    iter 64 582766354 = 1 ∧ iter 64 5244897185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582766354 ↔ P 5244897185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58342439. -/
theorem cell7_meet : iter 16 582766354 = iter 16 5244897185 := by
  decide +kernel
/-- Cell 8 at j = 3952: u = 419 + 3952*512 = 2023843, B = 1165733650, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 1165733650 = 1 ∧ iter 81 10491602849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165733650 ↔ P 10491602849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 87528746. -/
theorem cell8_meet : iter 18 1165733650 = iter 18 10491602849 := by
  decide +kernel
/-- Cell 9 at j = 3952: u = 675 + 3952*1024 = 4047523, B = 2331373330, arrivals 136/147. -/
theorem cell9_arrivals :
    iter 136 2331373330 = 1 ∧ iter 147 20982359969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2331373330 ↔ P 20982359969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2331373330 ≠ iter k 20982359969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3952: u = 163 + 3952*2048 = 8093859, B = 4662062866, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4662062866 = 1 ∧ iter 167 41958565793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4662062866 ↔ P 41958565793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 98, value 3521. -/
theorem cell10_meet : iter 98 4662062866 = iter 98 41958565793 := by
  decide +kernel
/-- Cell 11 at j = 3952: u = 1187 + 3952*4096 = 16188579, B = 9324621586, arrivals 84/84. -/
theorem cell11_arrivals :
    iter 84 9324621586 = 1 ∧ iter 84 83921594273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9324621586 ↔ P 83921594273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 693056. -/
theorem cell11_meet : iter 47 9324621586 = iter 47 83921594273 := by
  decide +kernel
/-- Cell 12 at j = 3952: u = 7331 + 3952*8192 = 32382115, B = 18652098322, arrivals 169/280. -/
theorem cell12_arrivals :
    iter 169 18652098322 = 1 ∧ iter 280 167868884897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18652098322 ↔ P 167868884897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18652098322 ≠ iter k 167868884897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3952: u = 3235 + 3952*16384 = 64752803, B = 37297614610, arrivals 235/113. -/
theorem cell13_arrivals :
    iter 235 37297614610 = 1 ∧ iter 113 335678531489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37297614610 ↔ P 335678531489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 37297614610 = iter 234 335678531489 := by
  decide +kernel
/-- Cell 14 at j = 3952: u = 11427 + 3952*32768 = 129510563, B = 74598084370, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 74598084370 = 1 ∧ iter 160 671382759329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74598084370 ↔ P 671382759329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 78855446. -/
theorem cell14_meet : iter 40 74598084370 = iter 40 671382759329 := by
  decide +kernel
/-- Cell 16 at j = 3952: u = 27811 + 3952*131072 = 518024355, B = 298382028562, arrivals 173/257. -/
theorem cell16_arrivals :
    iter 173 298382028562 = 1 ∧ iter 257 2685438257057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298382028562 ↔ P 2685438257057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 256, value 2. -/
theorem cell16_meet : iter 256 298382028562 = iter 256 2685438257057 := by
  decide +kernel
/-- Cell 17 at j = 3952: u = 224419 + 3952*262144 = 1036217507, B = 596861284114, arrivals 144/144. -/
theorem cell17_arrivals :
    iter 144 596861284114 = 1 ∧ iter 144 5371751557025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596861284114 ↔ P 5371751557025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 53, value 168436523. -/
theorem cell17_meet : iter 53 596861284114 = iter 53 5371751557025 := by
  decide +kernel
/-- Cell 18 at j = 3952: u = 93347 + 3952*524288 = 2072079523, B = 1193517805330, arrivals 91/164. -/
theorem cell18_arrivals :
    iter 91 1193517805330 = 1 ∧ iter 164 10741660247969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193517805330 ↔ P 10741660247969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1193517805330 ≠ iter k 10741660247969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3952: u = 409824419 + 3952*452984832 = 1790605880483, B = 1031388987158290, arrivals 310/364. -/
theorem cell28_arrivals :
    iter 310 1031388987158290 = 1 ∧ iter 364 9282500884424609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031388987158290 ↔ P 9282500884424609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 363, value 2. -/
theorem cell28_meet : iter 363 1031388987158290 = iter 363 9282500884424609 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3952: [3, 4, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36428050 ≠ iter k 327852449 ∧
    iter k 72854290 ≠ iter k 655688609 ∧
    iter k 2331373330 ≠ iter k 20982359969 ∧
    iter k 18652098322 ≠ iter k 167868884897 ∧
    iter k 1193517805330 ≠ iter k 10741660247969 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3952
