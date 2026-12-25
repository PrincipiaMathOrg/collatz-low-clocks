set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2747.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2747, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2747 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2747.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2747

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










/-- Cell 0 at j = 2747: u = 0 + 2747*2 = 5494, B = 3164626, arrivals 101/193. -/
theorem cell0_arrivals :
    iter 101 3164626 = 1 ∧ iter 193 28481633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3164626 ↔ P 28481633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 192, value 2. -/
theorem cell0_meet : iter 192 3164626 = iter 192 28481633 := by
  decide +kernel
/-- Cell 1 at j = 2747: u = 1 + 2747*4 = 10989, B = 6329746, arrivals 72/175. -/
theorem cell1_arrivals :
    iter 72 6329746 = 1 ∧ iter 175 56967713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6329746 ↔ P 56967713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6329746 ≠ iter k 56967713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2747: u = 7 + 2747*8 = 21983, B = 12662290, arrivals 111/119. -/
theorem cell2_arrivals :
    iter 111 12662290 = 1 ∧ iter 119 113960609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12662290 ↔ P 113960609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 12662290 = iter 118 113960609 := by
  decide +kernel
/-- Cell 3 at j = 2747: u = 11 + 2747*16 = 43963, B = 25322770, arrivals 104/112. -/
theorem cell3_arrivals :
    iter 104 25322770 = 1 ∧ iter 112 227904929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25322770 ↔ P 227904929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 25322770 = iter 111 227904929 := by
  decide +kernel
/-- Cell 4 at j = 2747: u = 19 + 2747*32 = 87923, B = 50643730, arrivals 178/140. -/
theorem cell4_arrivals :
    iter 178 50643730 = 1 ∧ iter 140 455793569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50643730 ↔ P 455793569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 50643730 = iter 177 455793569 := by
  decide +kernel
/-- Cell 5 at j = 2747: u = 3 + 2747*64 = 175811, B = 101267218, arrivals 79/179. -/
theorem cell5_arrivals :
    iter 79 101267218 = 1 ∧ iter 179 911404961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101267218 ↔ P 911404961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 101267218 = iter 178 911404961 := by
  decide +kernel
/-- Cell 6 at j = 2747: u = 99 + 2747*128 = 351715, B = 202587922, arrivals 142/180. -/
theorem cell6_arrivals :
    iter 142 202587922 = 1 ∧ iter 180 1823291297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202587922 ↔ P 1823291297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 202587922 = iter 179 1823291297 := by
  decide +kernel
/-- Cell 7 at j = 2747: u = 35 + 2747*256 = 703267, B = 405081874, arrivals 146/78. -/
theorem cell7_arrivals :
    iter 146 405081874 = 1 ∧ iter 78 3645736865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405081874 ↔ P 3645736865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 405081874 = iter 145 3645736865 := by
  decide +kernel
/-- Cell 8 at j = 2747: u = 419 + 2747*512 = 1406883, B = 810364690, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 810364690 = 1 ∧ iter 109 7293282209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810364690 ↔ P 7293282209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 83, value 27506. -/
theorem cell8_meet : iter 83 810364690 = iter 83 7293282209 := by
  decide +kernel
/-- Cell 9 at j = 2747: u = 675 + 2747*1024 = 2813603, B = 1620635410, arrivals 145/183. -/
theorem cell9_arrivals :
    iter 145 1620635410 = 1 ∧ iter 183 14585718689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1620635410 ↔ P 14585718689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 1620635410 = iter 182 14585718689 := by
  decide +kernel
/-- Cell 10 at j = 2747: u = 163 + 2747*2048 = 5626019, B = 3240587026, arrivals 130/203. -/
theorem cell10_arrivals :
    iter 130 3240587026 = 1 ∧ iter 203 29165283233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3240587026 ↔ P 29165283233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3240587026 ≠ iter k 29165283233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2747: u = 1187 + 2747*4096 = 11252899, B = 6481669906, arrivals 131/196. -/
theorem cell11_arrivals :
    iter 131 6481669906 = 1 ∧ iter 196 58335029153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6481669906 ↔ P 58335029153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6481669906 ≠ iter k 58335029153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2747: u = 7331 + 2747*8192 = 22510755, B = 12966194962, arrivals 151/151. -/
theorem cell12_arrivals :
    iter 151 12966194962 = 1 ∧ iter 151 116695754657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12966194962 ↔ P 116695754657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 234183008. -/
theorem cell12_meet : iter 47 12966194962 = iter 47 116695754657 := by
  decide +kernel
/-- Cell 13 at j = 2747: u = 3235 + 2747*16384 = 45010083, B = 25925807890, arrivals 133/206. -/
theorem cell13_arrivals :
    iter 133 25925807890 = 1 ∧ iter 206 233332271009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25925807890 ↔ P 233332271009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25925807890 ≠ iter k 233332271009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2747: u = 11427 + 2747*32768 = 90025123, B = 51854470930, arrivals 150/196. -/
theorem cell14_arrivals :
    iter 150 51854470930 = 1 ∧ iter 196 466690238369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51854470930 ↔ P 466690238369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 51854470930 = iter 195 466690238369 := by
  decide +kernel
/-- Cell 16 at j = 2747: u = 27811 + 2747*131072 = 360082595, B = 207407574802, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 207407574802 = 1 ∧ iter 136 1866668173217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207407574802 ↔ P 1866668173217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 410619710. -/
theorem cell16_meet : iter 28 207407574802 = iter 28 1866668173217 := by
  decide +kernel
/-- Cell 17 at j = 2747: u = 224419 + 2747*262144 = 720333987, B = 414912376594, arrivals 256/256. -/
theorem cell17_arrivals :
    iter 256 414912376594 = 1 ∧ iter 256 3734211389345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414912376594 ↔ P 3734211389345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 112660247. -/
theorem cell17_meet : iter 80 414912376594 = iter 80 3734211389345 := by
  decide +kernel
/-- Cell 18 at j = 2747: u = 93347 + 2747*524288 = 1440312483, B = 829619990290, arrivals 89/135. -/
theorem cell18_arrivals :
    iter 89 829619990290 = 1 ∧ iter 135 7466579912609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829619990290 ↔ P 7466579912609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 2. -/
theorem cell18_meet : iter 134 829619990290 = iter 134 7466579912609 := by
  decide +kernel
/-- Cell 28 at j = 2747: u = 409824419 + 2747*452984832 = 1244759157923, B = 716981274963730, arrivals 311/300. -/
theorem cell28_arrivals :
    iter 311 716981274963730 = 1 ∧ iter 300 6452831474673569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716981274963730 ↔ P 6452831474673569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 716981274963730 ≠ iter k 6452831474673569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2747: [1, 10, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6329746 ≠ iter k 56967713 ∧
    iter k 3240587026 ≠ iter k 29165283233 ∧
    iter k 6481669906 ≠ iter k 58335029153 ∧
    iter k 25925807890 ≠ iter k 233332271009 ∧
    iter k 716981274963730 ≠ iter k 6452831474673569 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2747
