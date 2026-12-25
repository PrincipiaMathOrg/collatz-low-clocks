set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2769.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2769, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2769 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2769.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2769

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










/-- Cell 0 at j = 2769: u = 0 + 2769*2 = 5538, B = 3189970, arrivals 155/155. -/
theorem cell0_arrivals :
    iter 155 3189970 = 1 ∧ iter 155 28709729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3189970 ↔ P 28709729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 1370. -/
theorem cell0_meet : iter 73 3189970 = iter 73 28709729 := by
  decide +kernel
/-- Cell 1 at j = 2769: u = 1 + 2769*4 = 11077, B = 6380434, arrivals 91/129. -/
theorem cell1_arrivals :
    iter 91 6380434 = 1 ∧ iter 129 57423905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6380434 ↔ P 57423905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6380434 = iter 128 57423905 := by
  decide +kernel
/-- Cell 2 at j = 2769: u = 7 + 2769*8 = 22159, B = 12763666, arrivals 103/176. -/
theorem cell2_arrivals :
    iter 103 12763666 = 1 ∧ iter 176 114872993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12763666 ↔ P 114872993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12763666 ≠ iter k 114872993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2769: u = 11 + 2769*16 = 44315, B = 25525522, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 25525522 = 1 ∧ iter 101 229729697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25525522 ↔ P 229729697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 11540. -/
theorem cell3_meet : iter 65 25525522 = iter 65 229729697 := by
  decide +kernel
/-- Cell 4 at j = 2769: u = 19 + 2769*32 = 88627, B = 51049234, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 51049234 = 1 ∧ iter 132 459443105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51049234 ↔ P 459443105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 2046584. -/
theorem cell4_meet : iter 30 51049234 = iter 30 459443105 := by
  decide +kernel
/-- Cell 5 at j = 2769: u = 3 + 2769*64 = 177219, B = 102078226, arrivals 171/141. -/
theorem cell5_arrivals :
    iter 171 102078226 = 1 ∧ iter 141 918704033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102078226 ↔ P 918704033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 102078226 = iter 170 918704033 := by
  decide +kernel
/-- Cell 6 at j = 2769: u = 99 + 2769*128 = 354531, B = 204209938, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 204209938 = 1 ∧ iter 161 1837889441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204209938 ↔ P 1837889441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 58217636. -/
theorem cell6_meet : iter 24 204209938 = iter 24 1837889441 := by
  decide +kernel
/-- Cell 7 at j = 2769: u = 35 + 2769*256 = 708899, B = 408325906, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 408325906 = 1 ∧ iter 108 3674933153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408325906 ↔ P 3674933153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 61318046. -/
theorem cell7_meet : iter 17 408325906 = iter 17 3674933153 := by
  decide +kernel
/-- Cell 8 at j = 2769: u = 419 + 2769*512 = 1418147, B = 816852754, arrivals 163/106. -/
theorem cell8_arrivals :
    iter 163 816852754 = 1 ∧ iter 106 7351674785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816852754 ↔ P 7351674785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 816852754 ≠ iter k 7351674785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2769: u = 675 + 2769*1024 = 2836131, B = 1633611538, arrivals 221/80. -/
theorem cell9_arrivals :
    iter 221 1633611538 = 1 ∧ iter 80 14702503841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1633611538 ↔ P 14702503841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1633611538 ≠ iter k 14702503841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2769: u = 163 + 2769*2048 = 5671075, B = 3266539282, arrivals 165/165. -/
theorem cell10_arrivals :
    iter 165 3266539282 = 1 ∧ iter 165 29398853537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3266539282 ↔ P 29398853537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 25607. -/
theorem cell10_meet : iter 55 3266539282 = iter 55 29398853537 := by
  decide +kernel
/-- Cell 11 at j = 2769: u = 1187 + 2769*4096 = 11343011, B = 6533574418, arrivals 101/185. -/
theorem cell11_arrivals :
    iter 101 6533574418 = 1 ∧ iter 185 58802169761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6533574418 ↔ P 58802169761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6533574418 = iter 184 58802169761 := by
  decide +kernel
/-- Cell 12 at j = 2769: u = 7331 + 2769*8192 = 22690979, B = 13070003986, arrivals 232/335. -/
theorem cell12_arrivals :
    iter 232 13070003986 = 1 ∧ iter 335 117630035873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13070003986 ↔ P 117630035873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13070003986 ≠ iter k 117630035873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2769: u = 3235 + 2769*16384 = 45370531, B = 26133425938, arrivals 168/149. -/
theorem cell13_arrivals :
    iter 168 26133425938 = 1 ∧ iter 149 235200833441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26133425938 ↔ P 235200833441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26133425938 ≠ iter k 235200833441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2769: u = 11427 + 2769*32768 = 90746019, B = 52269707026, arrivals 188/169. -/
theorem cell14_arrivals :
    iter 188 52269707026 = 1 ∧ iter 169 470427363233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52269707026 ↔ P 470427363233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52269707026 ≠ iter k 470427363233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2769: u = 27811 + 2769*131072 = 362966179, B = 209068519186, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 209068519186 = 1 ∧ iter 171 1881616672673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209068519186 ↔ P 1881616672673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 130963079. -/
theorem cell16_meet : iter 36 209068519186 = iter 36 1881616672673 := by
  decide +kernel
/-- Cell 17 at j = 2769: u = 224419 + 2769*262144 = 726101155, B = 418234265362, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 418234265362 = 1 ∧ iter 118 3764108388257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418234265362 ↔ P 3764108388257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 46, value 62170760. -/
theorem cell17_meet : iter 46 418234265362 = iter 46 3764108388257 := by
  decide +kernel
/-- Cell 18 at j = 2769: u = 93347 + 2769*524288 = 1451846819, B = 836263767826, arrivals 154/173. -/
theorem cell18_arrivals :
    iter 154 836263767826 = 1 ∧ iter 173 7526373910433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836263767826 ↔ P 7526373910433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 836263767826 ≠ iter k 7526373910433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2769: u = 409824419 + 2769*452984832 = 1254724824227, B = 722721498754834, arrivals 159/189. -/
theorem cell28_arrivals :
    iter 159 722721498754834 = 1 ∧ iter 189 6504493488793505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722721498754834 ↔ P 6504493488793505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 188, value 2. -/
theorem cell28_meet : iter 188 722721498754834 = iter 188 6504493488793505 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2769: [2, 8, 9, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12763666 ≠ iter k 114872993 ∧
    iter k 816852754 ≠ iter k 7351674785 ∧
    iter k 1633611538 ≠ iter k 14702503841 ∧
    iter k 13070003986 ≠ iter k 117630035873 ∧
    iter k 26133425938 ≠ iter k 235200833441 ∧
    iter k 52269707026 ≠ iter k 470427363233 ∧
    iter k 836263767826 ≠ iter k 7526373910433 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2769
