set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 527.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 527, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 527 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 527.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ527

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










/-- Cell 0 at j = 527: u = 0 + 527*2 = 1054, B = 607186, arrivals 67/105. -/
theorem cell0_arrivals :
    iter 67 607186 = 1 ∧ iter 105 5464673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607186 ↔ P 5464673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 607186 = iter 104 5464673 := by
  decide +kernel
/-- Cell 1 at j = 527: u = 1 + 527*4 = 2109, B = 1214866, arrivals 44/144. -/
theorem cell1_arrivals :
    iter 44 1214866 = 1 ∧ iter 144 10933793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214866 ↔ P 10933793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 1214866 = iter 143 10933793 := by
  decide +kernel
/-- Cell 2 at j = 527: u = 7 + 527*8 = 4223, B = 2432530, arrivals 88/115. -/
theorem cell2_arrivals :
    iter 88 2432530 = 1 ∧ iter 115 21892769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2432530 ↔ P 21892769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2432530 ≠ iter k 21892769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 527: u = 11 + 527*16 = 8443, B = 4863250, arrivals 89/89. -/
theorem cell3_arrivals :
    iter 89 4863250 = 1 ∧ iter 89 43769249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4863250 ↔ P 43769249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 123383. -/
theorem cell3_meet : iter 37 4863250 = iter 37 43769249 := by
  decide +kernel
/-- Cell 4 at j = 527: u = 19 + 527*32 = 16883, B = 9724690, arrivals 79/147. -/
theorem cell4_arrivals :
    iter 79 9724690 = 1 ∧ iter 147 87522209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9724690 ↔ P 87522209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 9724690 = iter 146 87522209 := by
  decide +kernel
/-- Cell 5 at j = 527: u = 3 + 527*64 = 33731, B = 19429138, arrivals 129/110. -/
theorem cell5_arrivals :
    iter 129 19429138 = 1 ∧ iter 110 174862241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19429138 ↔ P 174862241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19429138 ≠ iter k 174862241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 527: u = 99 + 527*128 = 67555, B = 38911762, arrivals 165/84. -/
theorem cell6_arrivals :
    iter 165 38911762 = 1 ∧ iter 84 350205857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38911762 ↔ P 350205857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 38911762 ≠ iter k 350205857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 527: u = 35 + 527*256 = 134947, B = 77729554, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 77729554 = 1 ∧ iter 85 699565985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77729554 ↔ P 699565985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 17508899. -/
theorem cell7_meet : iter 18 77729554 = iter 18 699565985 := by
  decide +kernel
/-- Cell 8 at j = 527: u = 419 + 527*512 = 270243, B = 155660050, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 155660050 = 1 ∧ iter 167 1400940449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155660050 ↔ P 1400940449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 3002204. -/
theorem cell8_meet : iter 58 155660050 = iter 58 1400940449 := by
  decide +kernel
/-- Cell 9 at j = 527: u = 675 + 527*1024 = 540323, B = 311226130, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 311226130 = 1 ∧ iter 122 2801035169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311226130 ↔ P 2801035169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 2960894. -/
theorem cell9_meet : iter 40 311226130 = iter 40 2801035169 := by
  decide +kernel
/-- Cell 10 at j = 527: u = 163 + 527*2048 = 1079459, B = 621768466, arrivals 199/180. -/
theorem cell10_arrivals :
    iter 199 621768466 = 1 ∧ iter 180 5595916193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621768466 ↔ P 5595916193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 621768466 ≠ iter k 5595916193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 527: u = 1187 + 527*4096 = 2159779, B = 1244032786, arrivals 181/135. -/
theorem cell11_arrivals :
    iter 181 1244032786 = 1 ∧ iter 135 11196295073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244032786 ↔ P 11196295073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 1244032786 = iter 180 11196295073 := by
  decide +kernel
/-- Cell 12 at j = 527: u = 7331 + 527*8192 = 4324515, B = 2490920722, arrivals 139/125. -/
theorem cell12_arrivals :
    iter 139 2490920722 = 1 ∧ iter 125 22418286497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2490920722 ↔ P 22418286497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 2490920722 = iter 138 22418286497 := by
  decide +kernel
/-- Cell 13 at j = 527: u = 3235 + 527*16384 = 8637603, B = 4975259410, arrivals 183/172. -/
theorem cell13_arrivals :
    iter 183 4975259410 = 1 ∧ iter 172 44777334689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4975259410 ↔ P 44777334689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4975259410 ≠ iter k 44777334689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 527: u = 11427 + 527*32768 = 17280163, B = 9953373970, arrivals 138/184. -/
theorem cell14_arrivals :
    iter 138 9953373970 = 1 ∧ iter 184 89580365729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9953373970 ↔ P 89580365729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 9953373970 = iter 183 89580365729 := by
  decide +kernel
/-- Cell 16 at j = 527: u = 27811 + 527*131072 = 69102755, B = 39803186962, arrivals 140/167. -/
theorem cell16_arrivals :
    iter 140 39803186962 = 1 ∧ iter 167 358228682657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39803186962 ↔ P 358228682657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39803186962 ≠ iter k 358228682657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 527: u = 224419 + 527*262144 = 138374307, B = 79703600914, arrivals 168/103. -/
theorem cell17_arrivals :
    iter 168 79703600914 = 1 ∧ iter 103 717332408225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79703600914 ↔ P 717332408225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 79703600914 ≠ iter k 717332408225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 527: u = 93347 + 527*524288 = 276393123, B = 159202438930, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 159202438930 = 1 ∧ iter 145 1432821950369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159202438930 ↔ P 1432821950369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 2401550. -/
theorem cell18_meet : iter 81 159202438930 = iter 81 1432821950369 := by
  decide +kernel
/-- Cell 28 at j = 527: u = 409824419 + 527*452984832 = 239132830883, B = 137740510588690, arrivals 182/239. -/
theorem cell28_arrivals :
    iter 182 137740510588690 = 1 ∧ iter 239 1239664595298209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137740510588690 ↔ P 1239664595298209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 137740510588690 ≠ iter k 1239664595298209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 527: [2, 5, 6, 10, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2432530 ≠ iter k 21892769 ∧
    iter k 19429138 ≠ iter k 174862241 ∧
    iter k 38911762 ≠ iter k 350205857 ∧
    iter k 621768466 ≠ iter k 5595916193 ∧
    iter k 4975259410 ≠ iter k 44777334689 ∧
    iter k 39803186962 ≠ iter k 358228682657 ∧
    iter k 79703600914 ≠ iter k 717332408225 ∧
    iter k 137740510588690 ≠ iter k 1239664595298209 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ527
