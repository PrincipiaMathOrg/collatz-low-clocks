set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 90.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 90, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 90 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 90.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ90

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










/-- Cell 0 at j = 90: u = 0 + 90*2 = 180, B = 103762, arrivals 66/169. -/
theorem cell0_arrivals :
    iter 66 103762 = 1 ∧ iter 169 933857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103762 ↔ P 933857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 103762 ≠ iter k 933857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 90: u = 1 + 90*4 = 361, B = 208018, arrivals 132/105. -/
theorem cell1_arrivals :
    iter 132 208018 = 1 ∧ iter 105 1872161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208018 ↔ P 1872161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 208018 ≠ iter k 1872161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 90: u = 7 + 90*8 = 727, B = 418834, arrivals 95/160. -/
theorem cell2_arrivals :
    iter 95 418834 = 1 ∧ iter 160 3769505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418834 ↔ P 3769505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 418834 ≠ iter k 3769505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 90: u = 11 + 90*16 = 1451, B = 835858, arrivals 107/115. -/
theorem cell3_arrivals :
    iter 107 835858 = 1 ∧ iter 115 7522721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835858 ↔ P 7522721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 835858 = iter 114 7522721 := by
  decide +kernel
/-- Cell 4 at j = 90: u = 19 + 90*32 = 2899, B = 1669906, arrivals 62/62. -/
theorem cell4_arrivals :
    iter 62 1669906 = 1 ∧ iter 62 15029153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1669906 ↔ P 15029153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 9416. -/
theorem cell4_meet : iter 36 1669906 = iter 36 15029153 := by
  decide +kernel
/-- Cell 5 at j = 90: u = 3 + 90*64 = 5763, B = 3319570, arrivals 98/117. -/
theorem cell5_arrivals :
    iter 98 3319570 = 1 ∧ iter 117 29876129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3319570 ↔ P 29876129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3319570 ≠ iter k 29876129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 90: u = 99 + 90*128 = 11619, B = 6692626, arrivals 110/137. -/
theorem cell6_arrivals :
    iter 110 6692626 = 1 ∧ iter 137 60233633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6692626 ↔ P 60233633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6692626 ≠ iter k 60233633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 90: u = 35 + 90*256 = 23075, B = 13291282, arrivals 111/81. -/
theorem cell7_arrivals :
    iter 111 13291282 = 1 ∧ iter 81 119621537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13291282 ↔ P 119621537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 110, value 2. -/
theorem cell7_meet : iter 110 13291282 = iter 110 119621537 := by
  decide +kernel
/-- Cell 8 at j = 90: u = 419 + 90*512 = 46499, B = 26783506, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 26783506 = 1 ∧ iter 131 241051553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26783506 ↔ P 241051553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 15271274. -/
theorem cell8_meet : iter 23 26783506 = iter 23 241051553 := by
  decide +kernel
/-- Cell 9 at j = 90: u = 675 + 90*1024 = 92835, B = 53473042, arrivals 83/148. -/
theorem cell9_arrivals :
    iter 83 53473042 = 1 ∧ iter 148 481257377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53473042 ↔ P 481257377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 53473042 ≠ iter k 481257377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 90: u = 163 + 90*2048 = 184483, B = 106262290, arrivals 76/103. -/
theorem cell10_arrivals :
    iter 76 106262290 = 1 ∧ iter 103 956360609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106262290 ↔ P 956360609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 106262290 ≠ iter k 956360609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 90: u = 1187 + 90*4096 = 369827, B = 213020434, arrivals 169/161. -/
theorem cell11_arrivals :
    iter 169 213020434 = 1 ∧ iter 161 1917183905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213020434 ↔ P 1917183905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 213020434 = iter 168 1917183905 := by
  decide +kernel
/-- Cell 12 at j = 90: u = 7331 + 90*8192 = 744611, B = 428896018, arrivals 86/132. -/
theorem cell12_arrivals :
    iter 86 428896018 = 1 ∧ iter 132 3860064161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428896018 ↔ P 3860064161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2. -/
theorem cell12_meet : iter 131 428896018 = iter 131 3860064161 := by
  decide +kernel
/-- Cell 13 at j = 90: u = 3235 + 90*16384 = 1477795, B = 851210002, arrivals 79/217. -/
theorem cell13_arrivals :
    iter 79 851210002 = 1 ∧ iter 217 7660890017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851210002 ↔ P 7660890017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 851210002 = iter 216 7660890017 := by
  decide +kernel
/-- Cell 14 at j = 90: u = 11427 + 90*32768 = 2960547, B = 1705275154, arrivals 164/286. -/
theorem cell14_arrivals :
    iter 164 1705275154 = 1 ∧ iter 286 15347476385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1705275154 ↔ P 15347476385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 285, value 2. -/
theorem cell14_meet : iter 285 1705275154 = iter 285 15347476385 := by
  decide +kernel
/-- Cell 16 at j = 90: u = 27811 + 90*131072 = 11824291, B = 6810791698, arrivals 104/212. -/
theorem cell16_arrivals :
    iter 104 6810791698 = 1 ∧ iter 212 61297125281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6810791698 ↔ P 61297125281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 6810791698 = iter 211 61297125281 := by
  decide +kernel
/-- Cell 17 at j = 90: u = 224419 + 90*262144 = 23817379, B = 13718810386, arrivals 118/121. -/
theorem cell17_arrivals :
    iter 118 13718810386 = 1 ∧ iter 121 123469293473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13718810386 ↔ P 123469293473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 13718810386 ≠ iter k 123469293473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 90: u = 93347 + 90*524288 = 47279267, B = 27232857874, arrivals 168/149. -/
theorem cell18_arrivals :
    iter 168 27232857874 = 1 ∧ iter 149 245095720865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27232857874 ↔ P 245095720865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 27232857874 ≠ iter k 245095720865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 90: u = 409824419 + 90*452984832 = 41178459299, B = 23718792556306, arrivals 181/146. -/
theorem cell28_arrivals :
    iter 181 23718792556306 = 1 ∧ iter 146 213469133006753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23718792556306 ↔ P 213469133006753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 23718792556306 ≠ iter k 213469133006753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 90: [0, 1, 2, 5, 6, 9, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 103762 ≠ iter k 933857 ∧
    iter k 208018 ≠ iter k 1872161 ∧
    iter k 418834 ≠ iter k 3769505 ∧
    iter k 3319570 ≠ iter k 29876129 ∧
    iter k 6692626 ≠ iter k 60233633 ∧
    iter k 53473042 ≠ iter k 481257377 ∧
    iter k 106262290 ≠ iter k 956360609 ∧
    iter k 13718810386 ≠ iter k 123469293473 ∧
    iter k 27232857874 ≠ iter k 245095720865 ∧
    iter k 23718792556306 ≠ iter k 213469133006753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ90
