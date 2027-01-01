set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1624.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1624, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1624 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1624.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1624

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










/-- Cell 0 at j = 1624: u = 0 + 1624*2 = 3248, B = 1870930, arrivals 224/113. -/
theorem cell0_arrivals :
    iter 224 1870930 = 1 ∧ iter 113 16838369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1870930 ↔ P 16838369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1870930 ≠ iter k 16838369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1624: u = 1 + 1624*4 = 6497, B = 3742354, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3742354 = 1 ∧ iter 90 33681185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3742354 ↔ P 33681185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 66683. -/
theorem cell1_meet : iter 28 3742354 = iter 28 33681185 := by
  decide +kernel
/-- Cell 2 at j = 1624: u = 7 + 1624*8 = 12999, B = 7487506, arrivals 134/107. -/
theorem cell2_arrivals :
    iter 134 7487506 = 1 ∧ iter 107 67387553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7487506 ↔ P 67387553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7487506 ≠ iter k 67387553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1624: u = 11 + 1624*16 = 25995, B = 14973202, arrivals 162/143. -/
theorem cell3_arrivals :
    iter 162 14973202 = 1 ∧ iter 143 134758817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14973202 ↔ P 134758817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14973202 ≠ iter k 134758817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1624: u = 19 + 1624*32 = 51987, B = 29944594, arrivals 136/93. -/
theorem cell4_arrivals :
    iter 136 29944594 = 1 ∧ iter 93 269501345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29944594 ↔ P 269501345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29944594 ≠ iter k 269501345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1624: u = 3 + 1624*64 = 103939, B = 59868946, arrivals 110/267. -/
theorem cell5_arrivals :
    iter 110 59868946 = 1 ∧ iter 267 538820513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59868946 ↔ P 538820513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59868946 ≠ iter k 538820513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1624: u = 99 + 1624*128 = 207971, B = 119791378, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 119791378 = 1 ∧ iter 95 1078122401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119791378 ↔ P 1078122401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 506513. -/
theorem cell6_meet : iter 38 119791378 = iter 38 1078122401 := by
  decide +kernel
/-- Cell 7 at j = 1624: u = 35 + 1624*256 = 415779, B = 239488786, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 239488786 = 1 ∧ iter 139 2155399073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239488786 ↔ P 2155399073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23975921. -/
theorem cell7_meet : iter 16 239488786 = iter 16 2155399073 := by
  decide +kernel
/-- Cell 8 at j = 1624: u = 419 + 1624*512 = 831907, B = 479178514, arrivals 159/159. -/
theorem cell8_arrivals :
    iter 159 479178514 = 1 ∧ iter 159 4312606625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479178514 ↔ P 4312606625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 35978969. -/
theorem cell8_meet : iter 18 479178514 = iter 18 4312606625 := by
  decide +kernel
/-- Cell 9 at j = 1624: u = 675 + 1624*1024 = 1663651, B = 958263058, arrivals 160/98. -/
theorem cell9_arrivals :
    iter 160 958263058 = 1 ∧ iter 98 8624367521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958263058 ↔ P 8624367521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 159, value 2. -/
theorem cell9_meet : iter 159 958263058 = iter 159 8624367521 := by
  decide +kernel
/-- Cell 10 at j = 1624: u = 163 + 1624*2048 = 3326115, B = 1915842322, arrivals 234/183. -/
theorem cell10_arrivals :
    iter 234 1915842322 = 1 ∧ iter 183 17242580897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1915842322 ↔ P 17242580897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1915842322 ≠ iter k 17242580897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1624: u = 1187 + 1624*4096 = 6653091, B = 3832180498, arrivals 151/116. -/
theorem cell11_arrivals :
    iter 151 3832180498 = 1 ∧ iter 116 34489624481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3832180498 ↔ P 34489624481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3832180498 ≠ iter k 34489624481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1624: u = 7331 + 1624*8192 = 13311139, B = 7667216146, arrivals 117/133. -/
theorem cell12_arrivals :
    iter 117 7667216146 = 1 ∧ iter 133 69004945313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7667216146 ↔ P 69004945313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 7667216146 = iter 132 69004945313 := by
  decide +kernel
/-- Cell 13 at j = 1624: u = 3235 + 1624*16384 = 26610851, B = 15327850258, arrivals 102/102. -/
theorem cell13_arrivals :
    iter 102 15327850258 = 1 ∧ iter 102 137950652321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15327850258 ↔ P 137950652321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 128. -/
theorem cell13_meet : iter 95 15327850258 = iter 95 137950652321 := by
  decide +kernel
/-- Cell 14 at j = 1624: u = 11427 + 1624*32768 = 53226659, B = 30658555666, arrivals 146/146. -/
theorem cell14_arrivals :
    iter 146 30658555666 = 1 ∧ iter 146 275927000993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30658555666 ↔ P 275927000993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 19204895. -/
theorem cell14_meet : iter 36 30658555666 = iter 36 275927000993 := by
  decide +kernel
/-- Cell 16 at j = 1624: u = 27811 + 1624*131072 = 212888739, B = 122623913746, arrivals 156/121. -/
theorem cell16_arrivals :
    iter 156 122623913746 = 1 ∧ iter 121 1103615223713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122623913746 ↔ P 1103615223713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122623913746 ≠ iter k 1103615223713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1624: u = 224419 + 1624*262144 = 425946275, B = 245345054482, arrivals 138/206. -/
theorem cell17_arrivals :
    iter 138 245345054482 = 1 ∧ iter 206 2208105490337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245345054482 ↔ P 2208105490337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 245345054482 = iter 205 2208105490337 := by
  decide +kernel
/-- Cell 18 at j = 1624: u = 93347 + 1624*524288 = 851537059, B = 490485346066, arrivals 139/177. -/
theorem cell18_arrivals :
    iter 139 490485346066 = 1 ∧ iter 177 4414368114593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490485346066 ↔ P 4414368114593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 490485346066 = iter 176 4414368114593 := by
  decide +kernel
/-- Cell 28 at j = 1624: u = 409824419 + 1624*452984832 = 736057191587, B = 423968942354194, arrivals 182/128. -/
theorem cell28_arrivals :
    iter 182 423968942354194 = 1 ∧ iter 128 3815720481187745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423968942354194 ↔ P 3815720481187745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 181, value 2. -/
theorem cell28_meet : iter 181 423968942354194 = iter 181 3815720481187745 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1624: [0, 2, 3, 4, 5, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1870930 ≠ iter k 16838369 ∧
    iter k 7487506 ≠ iter k 67387553 ∧
    iter k 14973202 ≠ iter k 134758817 ∧
    iter k 29944594 ≠ iter k 269501345 ∧
    iter k 59868946 ≠ iter k 538820513 ∧
    iter k 1915842322 ≠ iter k 17242580897 ∧
    iter k 3832180498 ≠ iter k 34489624481 ∧
    iter k 122623913746 ≠ iter k 1103615223713 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1624
