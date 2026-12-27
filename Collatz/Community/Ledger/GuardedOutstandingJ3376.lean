set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3376.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3376, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3376 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3376.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3376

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










/-- Cell 0 at j = 3376: u = 0 + 3376*2 = 6752, B = 3889234, arrivals 141/160. -/
theorem cell0_arrivals :
    iter 141 3889234 = 1 ∧ iter 160 35003105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3889234 ↔ P 35003105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3889234 ≠ iter k 35003105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3376: u = 1 + 3376*4 = 13505, B = 7778962, arrivals 161/115. -/
theorem cell1_arrivals :
    iter 161 7778962 = 1 ∧ iter 115 70010657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7778962 ↔ P 70010657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7778962 = iter 160 70010657 := by
  decide +kernel
/-- Cell 2 at j = 3376: u = 7 + 3376*8 = 27015, B = 15560722, arrivals 116/119. -/
theorem cell2_arrivals :
    iter 116 15560722 = 1 ∧ iter 119 140046497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15560722 ↔ P 140046497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15560722 ≠ iter k 140046497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3376: u = 11 + 3376*16 = 54027, B = 31119634, arrivals 144/163. -/
theorem cell3_arrivals :
    iter 144 31119634 = 1 ∧ iter 163 280076705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31119634 ↔ P 280076705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31119634 ≠ iter k 280076705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3376: u = 19 + 3376*32 = 108051, B = 62237458, arrivals 164/164. -/
theorem cell4_arrivals :
    iter 164 62237458 = 1 ∧ iter 164 560137121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62237458 ↔ P 560137121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 470. -/
theorem cell4_meet : iter 82 62237458 = iter 82 560137121 := by
  decide +kernel
/-- Cell 5 at j = 3376: u = 3 + 3376*64 = 216067, B = 124454674, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 124454674 = 1 ∧ iter 146 1120092065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124454674 ↔ P 1120092065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 7409. -/
theorem cell5_meet : iter 60 124454674 = iter 60 1120092065 := by
  decide +kernel
/-- Cell 6 at j = 3376: u = 99 + 3376*128 = 432227, B = 248962834, arrivals 139/109. -/
theorem cell6_arrivals :
    iter 139 248962834 = 1 ∧ iter 109 2240665505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248962834 ↔ P 2240665505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 248962834 = iter 138 2240665505 := by
  decide +kernel
/-- Cell 7 at j = 3376: u = 35 + 3376*256 = 864291, B = 497831698, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 497831698 = 1 ∧ iter 140 4480485281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497831698 ↔ P 4480485281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49839383. -/
theorem cell7_meet : iter 16 497831698 = iter 16 4480485281 := by
  decide +kernel
/-- Cell 8 at j = 3376: u = 419 + 3376*512 = 1728931, B = 995864338, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 995864338 = 1 ∧ iter 160 8962779041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995864338 ↔ P 8962779041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 74774162. -/
theorem cell8_meet : iter 18 995864338 = iter 18 8962779041 := by
  decide +kernel
/-- Cell 9 at j = 3376: u = 675 + 3376*1024 = 3457699, B = 1991634706, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1991634706 = 1 ∧ iter 150 17924712353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1991634706 ↔ P 17924712353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 421544. -/
theorem cell9_meet : iter 55 1991634706 = iter 55 17924712353 := by
  decide +kernel
/-- Cell 10 at j = 3376: u = 163 + 3376*2048 = 6914211, B = 3982585618, arrivals 78/178. -/
theorem cell10_arrivals :
    iter 78 3982585618 = 1 ∧ iter 178 35843270561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3982585618 ↔ P 35843270561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 3982585618 = iter 177 35843270561 := by
  decide +kernel
/-- Cell 11 at j = 3376: u = 1187 + 3376*4096 = 13829283, B = 7965667090, arrivals 125/171. -/
theorem cell11_arrivals :
    iter 125 7965667090 = 1 ∧ iter 171 71691003809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7965667090 ↔ P 71691003809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 7965667090 = iter 170 71691003809 := by
  decide +kernel
/-- Cell 12 at j = 3376: u = 7331 + 3376*8192 = 27663523, B = 15934189330, arrivals 267/161. -/
theorem cell12_arrivals :
    iter 267 15934189330 = 1 ∧ iter 161 143407703969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15934189330 ↔ P 143407703969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 15934189330 = iter 266 143407703969 := by
  decide +kernel
/-- Cell 13 at j = 3376: u = 3235 + 3376*16384 = 55315619, B = 31861796626, arrivals 146/116. -/
theorem cell13_arrivals :
    iter 146 31861796626 = 1 ∧ iter 116 286756169633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31861796626 ↔ P 286756169633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 31861796626 = iter 145 286756169633 := by
  decide +kernel
/-- Cell 14 at j = 3376: u = 11427 + 3376*32768 = 110636195, B = 63726448402, arrivals 193/131. -/
theorem cell14_arrivals :
    iter 193 63726448402 = 1 ∧ iter 131 573538035617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63726448402 ↔ P 573538035617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 63726448402 = iter 192 573538035617 := by
  decide +kernel
/-- Cell 16 at j = 3376: u = 27811 + 3376*131072 = 442526883, B = 254895484690, arrivals 133/184. -/
theorem cell16_arrivals :
    iter 133 254895484690 = 1 ∧ iter 184 2294059362209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254895484690 ↔ P 2294059362209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 254895484690 ≠ iter k 2294059362209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3376: u = 224419 + 3376*262144 = 885222563, B = 509888196370, arrivals 150/250. -/
theorem cell17_arrivals :
    iter 150 509888196370 = 1 ∧ iter 250 4588993767329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509888196370 ↔ P 4588993767329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 509888196370 = iter 249 4588993767329 := by
  decide +kernel
/-- Cell 18 at j = 3376: u = 93347 + 3376*524288 = 1770089635, B = 1019571629842, arrivals 151/178. -/
theorem cell18_arrivals :
    iter 151 1019571629842 = 1 ∧ iter 178 9176144668577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019571629842 ↔ P 9176144668577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1019571629842 ≠ iter k 9176144668577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3376: u = 409824419 + 3376*452984832 = 1529686617251, B = 881099491536658, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 881099491536658 = 1 ∧ iter 175 7929895423829921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881099491536658 ↔ P 7929895423829921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 591390488. -/
theorem cell28_meet : iter 95 881099491536658 = iter 95 7929895423829921 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3376: [0, 2, 3, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3889234 ≠ iter k 35003105 ∧
    iter k 15560722 ≠ iter k 140046497 ∧
    iter k 31119634 ≠ iter k 280076705 ∧
    iter k 254895484690 ≠ iter k 2294059362209 ∧
    iter k 1019571629842 ≠ iter k 9176144668577 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3376
