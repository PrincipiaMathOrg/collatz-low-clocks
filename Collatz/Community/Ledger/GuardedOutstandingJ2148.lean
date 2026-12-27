set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2148.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2148, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2148 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2148.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2148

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










/-- Cell 0 at j = 2148: u = 0 + 2148*2 = 4296, B = 2474578, arrivals 115/218. -/
theorem cell0_arrivals :
    iter 115 2474578 = 1 ∧ iter 218 22271201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474578 ↔ P 22271201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2474578 ≠ iter k 22271201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2148: u = 1 + 2148*4 = 8593, B = 4949650, arrivals 124/154. -/
theorem cell1_arrivals :
    iter 124 4949650 = 1 ∧ iter 154 44546849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4949650 ↔ P 44546849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4949650 = iter 153 44546849 := by
  decide +kernel
/-- Cell 2 at j = 2148: u = 7 + 2148*8 = 17191, B = 9902098, arrivals 128/128. -/
theorem cell2_arrivals :
    iter 128 9902098 = 1 ∧ iter 128 89118881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9902098 ↔ P 89118881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 1154. -/
theorem cell2_meet : iter 105 9902098 = iter 105 89118881 := by
  decide +kernel
/-- Cell 3 at j = 2148: u = 11 + 2148*16 = 34379, B = 19802386, arrivals 145/129. -/
theorem cell3_arrivals :
    iter 145 19802386 = 1 ∧ iter 129 178221473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19802386 ↔ P 178221473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 19802386 = iter 144 178221473 := by
  decide +kernel
/-- Cell 4 at j = 2148: u = 19 + 2148*32 = 68755, B = 39602962, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 39602962 = 1 ∧ iter 127 356426657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39602962 ↔ P 356426657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 2126. -/
theorem cell4_meet : iter 76 39602962 = iter 76 356426657 := by
  decide +kernel
/-- Cell 5 at j = 2148: u = 3 + 2148*64 = 137475, B = 79185682, arrivals 131/147. -/
theorem cell5_arrivals :
    iter 131 79185682 = 1 ∧ iter 147 712671137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79185682 ↔ P 712671137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 79185682 = iter 146 712671137 := by
  decide +kernel
/-- Cell 6 at j = 2148: u = 99 + 2148*128 = 275043, B = 158424850, arrivals 102/129. -/
theorem cell6_arrivals :
    iter 102 158424850 = 1 ∧ iter 129 1425823649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158424850 ↔ P 1425823649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 158424850 ≠ iter k 1425823649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2148: u = 35 + 2148*256 = 549923, B = 316755730, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 316755730 = 1 ∧ iter 130 2850801569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316755730 ↔ P 2850801569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31711340. -/
theorem cell7_meet : iter 16 316755730 = iter 16 2850801569 := by
  decide +kernel
/-- Cell 8 at j = 2148: u = 419 + 2148*512 = 1100195, B = 633712402, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 633712402 = 1 ∧ iter 142 5703411617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633712402 ↔ P 5703411617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 15055274. -/
theorem cell8_meet : iter 26 633712402 = iter 26 5703411617 := by
  decide +kernel
/-- Cell 9 at j = 2148: u = 675 + 2148*1024 = 2200227, B = 1267330834, arrivals 162/132. -/
theorem cell9_arrivals :
    iter 162 1267330834 = 1 ∧ iter 132 11405977505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267330834 ↔ P 11405977505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1267330834 = iter 161 11405977505 := by
  decide +kernel
/-- Cell 10 at j = 2148: u = 163 + 2148*2048 = 4399267, B = 2533977874, arrivals 125/209. -/
theorem cell10_arrivals :
    iter 125 2533977874 = 1 ∧ iter 209 22805800865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2533977874 ↔ P 22805800865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2533977874 = iter 208 22805800865 := by
  decide +kernel
/-- Cell 11 at j = 2148: u = 1187 + 2148*4096 = 8799395, B = 5068451602, arrivals 191/137. -/
theorem cell11_arrivals :
    iter 191 5068451602 = 1 ∧ iter 137 45616064417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5068451602 ↔ P 45616064417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5068451602 = iter 190 45616064417 := by
  decide +kernel
/-- Cell 12 at j = 2148: u = 7331 + 2148*8192 = 17603747, B = 10139758354, arrivals 211/138. -/
theorem cell12_arrivals :
    iter 211 10139758354 = 1 ∧ iter 138 91257825185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10139758354 ↔ P 91257825185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10139758354 ≠ iter k 91257825185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2148: u = 3235 + 2148*16384 = 35196067, B = 20272934674, arrivals 166/136. -/
theorem cell13_arrivals :
    iter 166 20272934674 = 1 ∧ iter 136 182456412065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20272934674 ↔ P 182456412065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 20272934674 = iter 165 182456412065 := by
  decide +kernel
/-- Cell 14 at j = 2148: u = 11427 + 2148*32768 = 70397091, B = 40548724498, arrivals 110/213. -/
theorem cell14_arrivals :
    iter 110 40548724498 = 1 ∧ iter 213 364938520481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40548724498 ↔ P 364938520481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40548724498 ≠ iter k 364938520481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2148: u = 27811 + 2148*131072 = 281570467, B = 162184589074, arrivals 226/272. -/
theorem cell16_arrivals :
    iter 226 162184589074 = 1 ∧ iter 272 1459661301665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162184589074 ↔ P 1459661301665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 271, value 2. -/
theorem cell16_meet : iter 271 162184589074 = iter 271 1459661301665 := by
  decide +kernel
/-- Cell 17 at j = 2148: u = 224419 + 2148*262144 = 563309731, B = 324466405138, arrivals 140/216. -/
theorem cell17_arrivals :
    iter 140 324466405138 = 1 ∧ iter 216 2920197646241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324466405138 ↔ P 2920197646241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 324466405138 = iter 215 2920197646241 := by
  decide +kernel
/-- Cell 18 at j = 2148: u = 93347 + 2148*524288 = 1126263971, B = 648728047378, arrivals 141/217. -/
theorem cell18_arrivals :
    iter 141 648728047378 = 1 ∧ iter 217 5838552426401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648728047378 ↔ P 5838552426401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 648728047378 = iter 216 5838552426401 := by
  decide +kernel
/-- Cell 28 at j = 2148: u = 409824419 + 2148*452984832 = 973421243555, B = 560690636287762, arrivals 233/260. -/
theorem cell28_arrivals :
    iter 233 560690636287762 = 1 ∧ iter 260 5046215726589857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560690636287762 ↔ P 5046215726589857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 560690636287762 ≠ iter k 5046215726589857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2148: [0, 6, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2474578 ≠ iter k 22271201 ∧
    iter k 158424850 ≠ iter k 1425823649 ∧
    iter k 10139758354 ≠ iter k 91257825185 ∧
    iter k 40548724498 ≠ iter k 364938520481 ∧
    iter k 560690636287762 ≠ iter k 5046215726589857 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2148
