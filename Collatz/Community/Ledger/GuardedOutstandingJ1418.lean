set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1418.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1418, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1418 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1418.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1418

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










/-- Cell 0 at j = 1418: u = 0 + 1418*2 = 2836, B = 1633618, arrivals 173/135. -/
theorem cell0_arrivals :
    iter 173 1633618 = 1 ∧ iter 135 14702561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1633618 ↔ P 14702561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 1633618 = iter 172 14702561 := by
  decide +kernel
/-- Cell 1 at j = 1418: u = 1 + 1418*4 = 5673, B = 3267730, arrivals 117/117. -/
theorem cell1_arrivals :
    iter 117 3267730 = 1 ∧ iter 117 29409569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3267730 ↔ P 29409569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 124355. -/
theorem cell1_meet : iter 38 3267730 = iter 38 29409569 := by
  decide +kernel
/-- Cell 2 at j = 1418: u = 7 + 1418*8 = 11351, B = 6538258, arrivals 48/118. -/
theorem cell2_arrivals :
    iter 48 6538258 = 1 ∧ iter 118 58844321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6538258 ↔ P 58844321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 6538258 = iter 117 58844321 := by
  decide +kernel
/-- Cell 3 at j = 1418: u = 11 + 1418*16 = 22699, B = 13074706, arrivals 146/146. -/
theorem cell3_arrivals :
    iter 146 13074706 = 1 ∧ iter 146 117672353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13074706 ↔ P 117672353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 18935. -/
theorem cell3_meet : iter 76 13074706 = iter 76 117672353 := by
  decide +kernel
/-- Cell 4 at j = 1418: u = 19 + 1418*32 = 45395, B = 26147602, arrivals 158/82. -/
theorem cell4_arrivals :
    iter 158 26147602 = 1 ∧ iter 82 235328417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26147602 ↔ P 235328417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 26147602 = iter 157 235328417 := by
  decide +kernel
/-- Cell 5 at j = 1418: u = 3 + 1418*64 = 90755, B = 52274962, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 52274962 = 1 ∧ iter 178 470474657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52274962 ↔ P 470474657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 884135. -/
theorem cell5_meet : iter 36 52274962 = iter 36 470474657 := by
  decide +kernel
/-- Cell 6 at j = 1418: u = 99 + 1418*128 = 181603, B = 104603410, arrivals 122/149. -/
theorem cell6_arrivals :
    iter 122 104603410 = 1 ∧ iter 149 941430689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104603410 ↔ P 941430689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 104603410 ≠ iter k 941430689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1418: u = 35 + 1418*256 = 363043, B = 209112850, arrivals 142/123. -/
theorem cell7_arrivals :
    iter 142 209112850 = 1 ∧ iter 123 1882015649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209112850 ↔ P 1882015649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 209112850 ≠ iter k 1882015649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1418: u = 419 + 1418*512 = 726435, B = 418426642, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 418426642 = 1 ∧ iter 124 3765839777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418426642 ↔ P 3765839777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 109, value 38. -/
theorem cell8_meet : iter 109 418426642 = iter 109 3765839777 := by
  decide +kernel
/-- Cell 9 at j = 1418: u = 675 + 1418*1024 = 1452707, B = 836759314, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 836759314 = 1 ∧ iter 182 7530833825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836759314 ↔ P 7530833825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 25159502. -/
theorem cell9_meet : iter 32 836759314 = iter 32 7530833825 := by
  decide +kernel
/-- Cell 10 at j = 1418: u = 163 + 1418*2048 = 2904227, B = 1672834834, arrivals 210/126. -/
theorem cell10_arrivals :
    iter 210 1672834834 = 1 ∧ iter 126 15055513505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1672834834 ↔ P 15055513505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 209, value 2. -/
theorem cell10_meet : iter 209 1672834834 = iter 209 15055513505 := by
  decide +kernel
/-- Cell 11 at j = 1418: u = 1187 + 1418*4096 = 5809315, B = 3346165522, arrivals 127/165. -/
theorem cell11_arrivals :
    iter 127 3346165522 = 1 ∧ iter 165 30115489697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3346165522 ↔ P 30115489697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 3346165522 = iter 164 30115489697 := by
  decide +kernel
/-- Cell 12 at j = 1418: u = 7331 + 1418*8192 = 11623587, B = 6695186194, arrivals 128/147. -/
theorem cell12_arrivals :
    iter 128 6695186194 = 1 ∧ iter 147 60256675745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6695186194 ↔ P 60256675745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6695186194 ≠ iter k 60256675745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1418: u = 3235 + 1418*16384 = 23235747, B = 13383790354, arrivals 129/194. -/
theorem cell13_arrivals :
    iter 129 13383790354 = 1 ∧ iter 194 120454113185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13383790354 ↔ P 120454113185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13383790354 ≠ iter k 120454113185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1418: u = 11427 + 1418*32768 = 46476451, B = 26770435858, arrivals 160/149. -/
theorem cell14_arrivals :
    iter 160 26770435858 = 1 ∧ iter 149 240933922721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26770435858 ↔ P 240933922721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26770435858 ≠ iter k 240933922721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1418: u = 27811 + 1418*131072 = 185887907, B = 107071434514, arrivals 132/235. -/
theorem cell16_arrivals :
    iter 132 107071434514 = 1 ∧ iter 235 963642910625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107071434514 ↔ P 963642910625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 107071434514 ≠ iter k 963642910625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1418: u = 224419 + 1418*262144 = 371944611, B = 214240096018, arrivals 171/190. -/
theorem cell17_arrivals :
    iter 171 214240096018 = 1 ∧ iter 190 1928160864161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214240096018 ↔ P 1928160864161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 214240096018 ≠ iter k 1928160864161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1418: u = 93347 + 1418*524288 = 743533731, B = 428275429138, arrivals 161/218. -/
theorem cell18_arrivals :
    iter 161 428275429138 = 1 ∧ iter 218 3854478862241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428275429138 ↔ P 3854478862241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 428275429138 ≠ iter k 3854478862241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1418: u = 409824419 + 1418*452984832 = 642742316195, B = 370219574128402, arrivals 169/166. -/
theorem cell28_arrivals :
    iter 169 370219574128402 = 1 ∧ iter 166 3331976167155617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370219574128402 ↔ P 3331976167155617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 370219574128402 ≠ iter k 3331976167155617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1418: [6, 7, 12, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 104603410 ≠ iter k 941430689 ∧
    iter k 209112850 ≠ iter k 1882015649 ∧
    iter k 6695186194 ≠ iter k 60256675745 ∧
    iter k 13383790354 ≠ iter k 120454113185 ∧
    iter k 26770435858 ≠ iter k 240933922721 ∧
    iter k 107071434514 ≠ iter k 963642910625 ∧
    iter k 214240096018 ≠ iter k 1928160864161 ∧
    iter k 428275429138 ≠ iter k 3854478862241 ∧
    iter k 370219574128402 ≠ iter k 3331976167155617 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1418
