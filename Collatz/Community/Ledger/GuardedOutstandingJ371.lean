set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 371.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 371, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 371 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 371.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ371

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










/-- Cell 0 at j = 371: u = 0 + 371*2 = 742, B = 427474, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 427474 = 1 ∧ iter 141 3847265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427474 ↔ P 3847265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 47. -/
theorem cell0_meet : iter 75 427474 = iter 75 3847265 := by
  decide +kernel
/-- Cell 1 at j = 371: u = 1 + 371*4 = 1485, B = 855442, arrivals 58/142. -/
theorem cell1_arrivals :
    iter 58 855442 = 1 ∧ iter 142 7698977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855442 ↔ P 7698977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 855442 = iter 141 7698977 := by
  decide +kernel
/-- Cell 2 at j = 371: u = 7 + 371*8 = 2975, B = 1713682, arrivals 143/124. -/
theorem cell2_arrivals :
    iter 143 1713682 = 1 ∧ iter 124 15423137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1713682 ↔ P 15423137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1713682 ≠ iter k 15423137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 371: u = 11 + 371*16 = 5947, B = 3425554, arrivals 87/163. -/
theorem cell3_arrivals :
    iter 87 3425554 = 1 ∧ iter 163 30829985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3425554 ↔ P 30829985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 3425554 = iter 162 30829985 := by
  decide +kernel
/-- Cell 4 at j = 371: u = 19 + 371*32 = 11891, B = 6849298, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 6849298 = 1 ∧ iter 137 61643681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6849298 ↔ P 61643681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 247412. -/
theorem cell4_meet : iter 46 6849298 = iter 46 61643681 := by
  decide +kernel
/-- Cell 5 at j = 371: u = 3 + 371*64 = 23747, B = 13678354, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 13678354 = 1 ∧ iter 127 123105185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13678354 ↔ P 123105185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 11. -/
theorem cell5_meet : iter 117 13678354 = iter 117 123105185 := by
  decide +kernel
/-- Cell 6 at j = 371: u = 99 + 371*128 = 47587, B = 27410194, arrivals 109/147. -/
theorem cell6_arrivals :
    iter 109 27410194 = 1 ∧ iter 147 246691745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27410194 ↔ P 246691745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 27410194 = iter 146 246691745 := by
  decide +kernel
/-- Cell 7 at j = 371: u = 35 + 371*256 = 95011, B = 54726418, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 54726418 = 1 ∧ iter 110 492537761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54726418 ↔ P 492537761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 18491024. -/
theorem cell7_meet : iter 19 54726418 = iter 19 492537761 := by
  decide +kernel
/-- Cell 8 at j = 371: u = 419 + 371*512 = 190371, B = 109653778, arrivals 76/111. -/
theorem cell8_arrivals :
    iter 76 109653778 = 1 ∧ iter 111 986884001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109653778 ↔ P 986884001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 109653778 ≠ iter k 986884001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 371: u = 675 + 371*1024 = 380579, B = 219213586, arrivals 150/234. -/
theorem cell9_arrivals :
    iter 150 219213586 = 1 ∧ iter 234 1972922273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219213586 ↔ P 1972922273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 233, value 2. -/
theorem cell9_meet : iter 233 219213586 = iter 233 1972922273 := by
  decide +kernel
/-- Cell 10 at j = 371: u = 163 + 371*2048 = 759971, B = 437743378, arrivals 94/146. -/
theorem cell10_arrivals :
    iter 94 437743378 = 1 ∧ iter 146 3939690401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437743378 ↔ P 3939690401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 437743378 = iter 145 3939690401 := by
  decide +kernel
/-- Cell 11 at j = 371: u = 1187 + 371*4096 = 1520803, B = 875982610, arrivals 163/144. -/
theorem cell11_arrivals :
    iter 163 875982610 = 1 ∧ iter 144 7883843489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875982610 ↔ P 7883843489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 875982610 ≠ iter k 7883843489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 371: u = 7331 + 371*8192 = 3046563, B = 1754820370, arrivals 153/134. -/
theorem cell12_arrivals :
    iter 153 1754820370 = 1 ∧ iter 134 15793383329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1754820370 ↔ P 15793383329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1754820370 ≠ iter k 15793383329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 371: u = 3235 + 371*16384 = 6081699, B = 3503058706, arrivals 154/135. -/
theorem cell13_arrivals :
    iter 154 3503058706 = 1 ∧ iter 135 31527528353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3503058706 ↔ P 31527528353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3503058706 ≠ iter k 31527528353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 371: u = 11427 + 371*32768 = 12168355, B = 7008972562, arrivals 120/166. -/
theorem cell14_arrivals :
    iter 120 7008972562 = 1 ∧ iter 166 63080753057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7008972562 ↔ P 63080753057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 7008972562 = iter 165 63080753057 := by
  decide +kernel
/-- Cell 16 at j = 371: u = 27811 + 371*131072 = 48655523, B = 28025581330, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 28025581330 = 1 ∧ iter 168 252230231969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28025581330 ↔ P 252230231969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 187259384. -/
theorem cell16_meet : iter 31 28025581330 = iter 31 252230231969 := by
  decide +kernel
/-- Cell 17 at j = 371: u = 224419 + 371*262144 = 97479843, B = 56148389650, arrivals 158/185. -/
theorem cell17_arrivals :
    iter 158 56148389650 = 1 ∧ iter 185 505335506849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56148389650 ↔ P 505335506849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 56148389650 ≠ iter k 505335506849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 371: u = 93347 + 371*524288 = 194604195, B = 112092016402, arrivals 105/140. -/
theorem cell18_arrivals :
    iter 105 112092016402 = 1 ∧ iter 140 1008828147617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112092016402 ↔ P 1008828147617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 112092016402 ≠ iter k 1008828147617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 371: u = 409824419 + 371*452984832 = 168467197091, B = 97037105524498, arrivals 210/183. -/
theorem cell28_arrivals :
    iter 210 97037105524498 = 1 ∧ iter 183 873333949720481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97037105524498 ↔ P 873333949720481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 97037105524498 ≠ iter k 873333949720481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 371: [2, 8, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1713682 ≠ iter k 15423137 ∧
    iter k 109653778 ≠ iter k 986884001 ∧
    iter k 875982610 ≠ iter k 7883843489 ∧
    iter k 1754820370 ≠ iter k 15793383329 ∧
    iter k 3503058706 ≠ iter k 31527528353 ∧
    iter k 56148389650 ≠ iter k 505335506849 ∧
    iter k 112092016402 ≠ iter k 1008828147617 ∧
    iter k 97037105524498 ≠ iter k 873333949720481 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ371
