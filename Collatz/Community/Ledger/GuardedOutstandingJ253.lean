set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 253.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 253, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 253 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 253.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ253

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










/-- Cell 0 at j = 253: u = 0 + 253*2 = 506, B = 291538, arrivals 104/123. -/
theorem cell0_arrivals :
    iter 104 291538 = 1 ∧ iter 123 2623841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291538 ↔ P 2623841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 291538 ≠ iter k 2623841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 253: u = 1 + 253*4 = 1013, B = 583570, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 583570 = 1 ∧ iter 124 5252129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583570 ↔ P 5252129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 587. -/
theorem cell1_meet : iter 48 583570 = iter 48 5252129 := by
  decide +kernel
/-- Cell 2 at j = 253: u = 7 + 253*8 = 2031, B = 1169938, arrivals 98/217. -/
theorem cell2_arrivals :
    iter 98 1169938 = 1 ∧ iter 217 10529441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169938 ↔ P 10529441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1169938 ≠ iter k 10529441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 253: u = 11 + 253*16 = 4059, B = 2338066, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 2338066 = 1 ∧ iter 145 21042593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2338066 ↔ P 21042593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 197498. -/
theorem cell3_meet : iter 21 2338066 = iter 21 21042593 := by
  decide +kernel
/-- Cell 4 at j = 253: u = 19 + 253*32 = 8115, B = 4674322, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 4674322 = 1 ∧ iter 127 42068897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4674322 ↔ P 42068897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 47. -/
theorem cell4_meet : iter 61 4674322 = iter 61 42068897 := by
  decide +kernel
/-- Cell 5 at j = 253: u = 3 + 253*64 = 16195, B = 9328402, arrivals 174/109. -/
theorem cell5_arrivals :
    iter 174 9328402 = 1 ∧ iter 109 83955617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9328402 ↔ P 83955617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9328402 ≠ iter k 83955617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 253: u = 99 + 253*128 = 32483, B = 18710290, arrivals 121/129. -/
theorem cell6_arrivals :
    iter 121 18710290 = 1 ∧ iter 129 168392609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18710290 ↔ P 168392609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 18710290 = iter 128 168392609 := by
  decide +kernel
/-- Cell 7 at j = 253: u = 35 + 253*256 = 64803, B = 37326610, arrivals 279/57. -/
theorem cell7_arrivals :
    iter 279 37326610 = 1 ∧ iter 57 335939489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37326610 ↔ P 335939489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 278, value 2. -/
theorem cell7_meet : iter 278 37326610 = iter 278 335939489 := by
  decide +kernel
/-- Cell 8 at j = 253: u = 419 + 253*512 = 129955, B = 74854162, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 74854162 = 1 ∧ iter 112 673687457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74854162 ↔ P 673687457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 1185554. -/
theorem cell8_meet : iter 25 74854162 = iter 25 673687457 := by
  decide +kernel
/-- Cell 9 at j = 253: u = 675 + 253*1024 = 259747, B = 149614354, arrivals 124/197. -/
theorem cell9_arrivals :
    iter 124 149614354 = 1 ∧ iter 197 1346529185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149614354 ↔ P 1346529185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 149614354 ≠ iter k 1346529185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 253: u = 163 + 253*2048 = 518307, B = 298544914, arrivals 95/114. -/
theorem cell10_arrivals :
    iter 95 298544914 = 1 ∧ iter 114 2686904225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298544914 ↔ P 2686904225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 298544914 ≠ iter k 2686904225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 253: u = 1187 + 253*4096 = 1037475, B = 597585682, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 597585682 = 1 ∧ iter 172 5378271137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597585682 ↔ P 5378271137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 2842607. -/
theorem cell11_meet : iter 41 597585682 = iter 41 5378271137 := by
  decide +kernel
/-- Cell 12 at j = 253: u = 7331 + 253*8192 = 2079907, B = 1198026514, arrivals 97/135. -/
theorem cell12_arrivals :
    iter 97 1198026514 = 1 ∧ iter 135 10782238625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198026514 ↔ P 10782238625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 1198026514 = iter 134 10782238625 := by
  decide +kernel
/-- Cell 13 at j = 253: u = 3235 + 253*16384 = 4148387, B = 2389470994, arrivals 90/144. -/
theorem cell13_arrivals :
    iter 90 2389470994 = 1 ∧ iter 144 21505238945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2389470994 ↔ P 21505238945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 2389470994 = iter 143 21505238945 := by
  decide +kernel
/-- Cell 14 at j = 253: u = 11427 + 253*32768 = 8301731, B = 4781797138, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 4781797138 = 1 ∧ iter 164 43036174241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4781797138 ↔ P 43036174241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 97, value 21665. -/
theorem cell14_meet : iter 97 4781797138 = iter 97 43036174241 := by
  decide +kernel
/-- Cell 16 at j = 253: u = 27811 + 253*131072 = 33189027, B = 19116879634, arrivals 101/147. -/
theorem cell16_arrivals :
    iter 101 19116879634 = 1 ∧ iter 147 172051916705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19116879634 ↔ P 172051916705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 19116879634 = iter 146 172051916705 := by
  decide +kernel
/-- Cell 17 at j = 253: u = 224419 + 253*262144 = 66546851, B = 38330986258, arrivals 102/121. -/
theorem cell17_arrivals :
    iter 102 38330986258 = 1 ∧ iter 121 344978876321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38330986258 ↔ P 344978876321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 38330986258 ≠ iter k 344978876321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 253: u = 93347 + 253*524288 = 132738211, B = 76457209618, arrivals 187/117. -/
theorem cell18_arrivals :
    iter 187 76457209618 = 1 ∧ iter 117 688114886561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76457209618 ↔ P 688114886561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 76457209618 = iter 186 688114886561 := by
  decide +kernel
/-- Cell 28 at j = 253: u = 409824419 + 253*452984832 = 115014986915, B = 66248632463122, arrivals 211/260. -/
theorem cell28_arrivals :
    iter 211 66248632463122 = 1 ∧ iter 260 596237692168097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66248632463122 ↔ P 596237692168097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 66248632463122 ≠ iter k 596237692168097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 253: [0, 2, 5, 9, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 291538 ≠ iter k 2623841 ∧
    iter k 1169938 ≠ iter k 10529441 ∧
    iter k 9328402 ≠ iter k 83955617 ∧
    iter k 149614354 ≠ iter k 1346529185 ∧
    iter k 298544914 ≠ iter k 2686904225 ∧
    iter k 38330986258 ≠ iter k 344978876321 ∧
    iter k 66248632463122 ≠ iter k 596237692168097 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ253
