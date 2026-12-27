set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 170.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 170, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 170 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 170.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ170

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










/-- Cell 0 at j = 170: u = 0 + 170*2 = 340, B = 195922, arrivals 143/143. -/
theorem cell0_arrivals :
    iter 143 195922 = 1 ∧ iter 143 1763297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195922 ↔ P 1763297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 182. -/
theorem cell0_meet : iter 83 195922 = iter 83 1763297 := by
  decide +kernel
/-- Cell 1 at j = 170: u = 1 + 170*4 = 681, B = 392338, arrivals 125/68. -/
theorem cell1_arrivals :
    iter 125 392338 = 1 ∧ iter 68 3531041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392338 ↔ P 3531041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 392338 ≠ iter k 3531041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 170: u = 7 + 170*8 = 1367, B = 787474, arrivals 69/145. -/
theorem cell2_arrivals :
    iter 69 787474 = 1 ∧ iter 145 7087265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787474 ↔ P 7087265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 787474 = iter 144 7087265 := by
  decide +kernel
/-- Cell 3 at j = 170: u = 11 + 170*16 = 2731, B = 1573138, arrivals 89/70. -/
theorem cell3_arrivals :
    iter 89 1573138 = 1 ∧ iter 70 14158241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1573138 ↔ P 14158241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1573138 ≠ iter k 14158241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 170: u = 19 + 170*32 = 5459, B = 3144466, arrivals 90/147. -/
theorem cell4_arrivals :
    iter 90 3144466 = 1 ∧ iter 147 28300193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3144466 ↔ P 28300193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3144466 ≠ iter k 28300193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 170: u = 3 + 170*64 = 10883, B = 6268690, arrivals 91/194. -/
theorem cell5_arrivals :
    iter 91 6268690 = 1 ∧ iter 194 56418209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6268690 ↔ P 56418209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6268690 ≠ iter k 56418209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 170: u = 99 + 170*128 = 21859, B = 12590866, arrivals 149/92. -/
theorem cell6_arrivals :
    iter 149 12590866 = 1 ∧ iter 92 113317793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12590866 ↔ P 113317793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 12590866 ≠ iter k 113317793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 170: u = 35 + 170*256 = 43555, B = 25087762, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 25087762 = 1 ∧ iter 177 225789857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25087762 ↔ P 225789857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 125723. -/
theorem cell7_meet : iter 33 25087762 = iter 33 225789857 := by
  decide +kernel
/-- Cell 8 at j = 170: u = 419 + 170*512 = 87459, B = 50376466, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 50376466 = 1 ∧ iter 151 453388193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50376466 ↔ P 453388193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 12765944. -/
theorem cell8_meet : iter 21 50376466 = iter 21 453388193 := by
  decide +kernel
/-- Cell 9 at j = 170: u = 675 + 170*1024 = 174755, B = 100658962, arrivals 95/122. -/
theorem cell9_arrivals :
    iter 95 100658962 = 1 ∧ iter 122 905930657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100658962 ↔ P 905930657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 100658962 ≠ iter k 905930657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 170: u = 163 + 170*2048 = 348323, B = 200634130, arrivals 80/180. -/
theorem cell10_arrivals :
    iter 80 200634130 = 1 ∧ iter 180 1805707169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200634130 ↔ P 1805707169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 200634130 = iter 179 1805707169 := by
  decide +kernel
/-- Cell 11 at j = 170: u = 1187 + 170*4096 = 697507, B = 401764114, arrivals 208/219. -/
theorem cell11_arrivals :
    iter 208 401764114 = 1 ∧ iter 219 3615877025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401764114 ↔ P 3615877025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 401764114 ≠ iter k 3615877025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 170: u = 7331 + 170*8192 = 1399971, B = 806383378, arrivals 201/220. -/
theorem cell12_arrivals :
    iter 201 806383378 = 1 ∧ iter 220 7257450401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806383378 ↔ P 7257450401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 806383378 ≠ iter k 7257450401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 170: u = 3235 + 170*16384 = 2788515, B = 1606184722, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 1606184722 = 1 ∧ iter 156 14455662497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1606184722 ↔ P 14455662497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 12116. -/
theorem cell13_meet : iter 82 1606184722 = iter 82 14455662497 := by
  decide +kernel
/-- Cell 14 at j = 170: u = 11427 + 170*32768 = 5581987, B = 3215224594, arrivals 130/287. -/
theorem cell14_arrivals :
    iter 130 3215224594 = 1 ∧ iter 287 28937021345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3215224594 ↔ P 28937021345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3215224594 ≠ iter k 28937021345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 170: u = 27811 + 170*131072 = 22310051, B = 12850589458, arrivals 132/205. -/
theorem cell16_arrivals :
    iter 132 12850589458 = 1 ∧ iter 205 115655305121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12850589458 ↔ P 115655305121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 12850589458 ≠ iter k 115655305121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 170: u = 224419 + 170*262144 = 44788899, B = 25798405906, arrivals 130/130. -/
theorem cell17_arrivals :
    iter 130 25798405906 = 1 ∧ iter 130 232185653153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25798405906 ↔ P 232185653153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 107, value 344. -/
theorem cell17_meet : iter 107 25798405906 = iter 107 232185653153 := by
  decide +kernel
/-- Cell 18 at j = 170: u = 93347 + 170*524288 = 89222307, B = 51392048914, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 51392048914 = 1 ∧ iter 134 462528440225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51392048914 ↔ P 462528440225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 8594390. -/
theorem cell18_meet : iter 49 51392048914 = iter 49 462528440225 := by
  decide +kernel
/-- Cell 28 at j = 170: u = 409824419 + 170*452984832 = 77417245859, B = 44592333614866, arrivals 212/220. -/
theorem cell28_arrivals :
    iter 212 44592333614866 = 1 ∧ iter 220 401331002533793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44592333614866 ↔ P 401331002533793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 44592333614866 = iter 219 401331002533793 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 170: [1, 3, 4, 5, 6, 9, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 392338 ≠ iter k 3531041 ∧
    iter k 1573138 ≠ iter k 14158241 ∧
    iter k 3144466 ≠ iter k 28300193 ∧
    iter k 6268690 ≠ iter k 56418209 ∧
    iter k 12590866 ≠ iter k 113317793 ∧
    iter k 100658962 ≠ iter k 905930657 ∧
    iter k 401764114 ≠ iter k 3615877025 ∧
    iter k 806383378 ≠ iter k 7257450401 ∧
    iter k 3215224594 ≠ iter k 28937021345 ∧
    iter k 12850589458 ≠ iter k 115655305121 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ170
