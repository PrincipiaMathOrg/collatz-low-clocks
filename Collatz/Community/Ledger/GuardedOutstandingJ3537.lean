set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3537.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3537, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3537 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3537.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3537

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










/-- Cell 0 at j = 3537: u = 0 + 3537*2 = 7074, B = 4074706, arrivals 76/157. -/
theorem cell0_arrivals :
    iter 76 4074706 = 1 ∧ iter 157 36672353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4074706 ↔ P 36672353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4074706 ≠ iter k 36672353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3537: u = 1 + 3537*4 = 14149, B = 8149906, arrivals 93/131. -/
theorem cell1_arrivals :
    iter 93 8149906 = 1 ∧ iter 131 73349153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8149906 ↔ P 73349153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8149906 = iter 130 73349153 := by
  decide +kernel
/-- Cell 2 at j = 3537: u = 7 + 3537*8 = 28303, B = 16302610, arrivals 78/94. -/
theorem cell2_arrivals :
    iter 78 16302610 = 1 ∧ iter 94 146723489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16302610 ↔ P 146723489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 16302610 = iter 93 146723489 := by
  decide +kernel
/-- Cell 3 at j = 3537: u = 11 + 3537*16 = 56603, B = 32603410, arrivals 144/198. -/
theorem cell3_arrivals :
    iter 144 32603410 = 1 ∧ iter 198 293430689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32603410 ↔ P 293430689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 32603410 = iter 197 293430689 := by
  decide +kernel
/-- Cell 4 at j = 3537: u = 19 + 3537*32 = 113203, B = 65205010, arrivals 145/134. -/
theorem cell4_arrivals :
    iter 145 65205010 = 1 ∧ iter 134 586845089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65205010 ↔ P 586845089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65205010 ≠ iter k 586845089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3537: u = 3 + 3537*64 = 226371, B = 130389778, arrivals 192/135. -/
theorem cell5_arrivals :
    iter 192 130389778 = 1 ∧ iter 135 1173508001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130389778 ↔ P 1173508001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 130389778 ≠ iter k 1173508001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3537: u = 99 + 3537*128 = 452835, B = 260833042, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 260833042 = 1 ∧ iter 117 2347497377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260833042 ↔ P 2347497377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 13234511. -/
theorem cell6_meet : iter 36 260833042 = iter 36 2347497377 := by
  decide +kernel
/-- Cell 7 at j = 3537: u = 35 + 3537*256 = 905507, B = 521572114, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 521572114 = 1 ∧ iter 194 4694149025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521572114 ↔ P 4694149025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 78324158. -/
theorem cell7_meet : iter 17 521572114 = iter 17 4694149025 := by
  decide +kernel
/-- Cell 8 at j = 3537: u = 419 + 3537*512 = 1811363, B = 1043345170, arrivals 119/138. -/
theorem cell8_arrivals :
    iter 119 1043345170 = 1 ∧ iter 138 9390106529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043345170 ↔ P 9390106529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1043345170 ≠ iter k 9390106529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3537: u = 675 + 3537*1024 = 3622563, B = 2086596370, arrivals 104/242. -/
theorem cell9_arrivals :
    iter 104 2086596370 = 1 ∧ iter 242 18779367329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2086596370 ↔ P 18779367329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 2086596370 = iter 241 18779367329 := by
  decide +kernel
/-- Cell 10 at j = 3537: u = 163 + 3537*2048 = 7243939, B = 4172508946, arrivals 102/105. -/
theorem cell10_arrivals :
    iter 102 4172508946 = 1 ∧ iter 105 37552580513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4172508946 ↔ P 37552580513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4172508946 ≠ iter k 37552580513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3537: u = 1187 + 3537*4096 = 14488739, B = 8345513746, arrivals 179/141. -/
theorem cell11_arrivals :
    iter 179 8345513746 = 1 ∧ iter 141 75109623713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8345513746 ↔ P 75109623713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8345513746 = iter 178 75109623713 := by
  decide +kernel
/-- Cell 12 at j = 3537: u = 7331 + 3537*8192 = 28982435, B = 16693882642, arrivals 207/245. -/
theorem cell12_arrivals :
    iter 207 16693882642 = 1 ∧ iter 245 150244943777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16693882642 ↔ P 150244943777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16693882642 = iter 244 150244943777 := by
  decide +kernel
/-- Cell 13 at j = 3537: u = 3235 + 3537*16384 = 57953443, B = 33381183250, arrivals 154/219. -/
theorem cell13_arrivals :
    iter 154 33381183250 = 1 ∧ iter 219 300430649249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33381183250 ↔ P 300430649249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33381183250 ≠ iter k 300430649249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3537: u = 11427 + 3537*32768 = 115911843, B = 66765221650, arrivals 163/144. -/
theorem cell14_arrivals :
    iter 163 66765221650 = 1 ∧ iter 144 600886994849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66765221650 ↔ P 600886994849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66765221650 ≠ iter k 600886994849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3537: u = 27811 + 3537*131072 = 463629475, B = 267050577682, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 267050577682 = 1 ∧ iter 111 2403455199137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267050577682 ↔ P 2403455199137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 2481077. -/
theorem cell16_meet : iter 50 267050577682 = iter 50 2403455199137 := by
  decide +kernel
/-- Cell 17 at j = 3537: u = 224419 + 3537*262144 = 927427747, B = 534198382354, arrivals 166/166. -/
theorem cell17_arrivals :
    iter 166 534198382354 = 1 ∧ iter 166 4807785441185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534198382354 ↔ P 4807785441185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 125485652. -/
theorem cell17_meet : iter 39 534198382354 = iter 39 4807785441185 := by
  decide +kernel
/-- Cell 18 at j = 3537: u = 93347 + 3537*524288 = 1854500003, B = 1068192001810, arrivals 232/110. -/
theorem cell18_arrivals :
    iter 232 1068192001810 = 1 ∧ iter 110 9613728016289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068192001810 ↔ P 9613728016289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1068192001810 = iter 231 9613728016289 := by
  decide +kernel
/-- Cell 28 at j = 3537: u = 409824419 + 3537*452984832 = 1602617175203, B = 923107492917010, arrivals 118/256. -/
theorem cell28_arrivals :
    iter 118 923107492917010 = 1 ∧ iter 256 8307967436253089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923107492917010 ↔ P 8307967436253089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 923107492917010 = iter 255 8307967436253089 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3537: [0, 4, 5, 8, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4074706 ≠ iter k 36672353 ∧
    iter k 65205010 ≠ iter k 586845089 ∧
    iter k 130389778 ≠ iter k 1173508001 ∧
    iter k 1043345170 ≠ iter k 9390106529 ∧
    iter k 4172508946 ≠ iter k 37552580513 ∧
    iter k 33381183250 ≠ iter k 300430649249 ∧
    iter k 66765221650 ≠ iter k 600886994849 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3537
