set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1539.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1539, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1539 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1539.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1539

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










/-- Cell 0 at j = 1539: u = 0 + 1539*2 = 3078, B = 1773010, arrivals 86/81. -/
theorem cell0_arrivals :
    iter 86 1773010 = 1 ∧ iter 81 15957089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1773010 ↔ P 15957089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1773010 ≠ iter k 15957089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1539: u = 1 + 1539*4 = 6157, B = 3546514, arrivals 98/98. -/
theorem cell1_arrivals :
    iter 98 3546514 = 1 ∧ iter 98 31918625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3546514 ↔ P 31918625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 149789. -/
theorem cell1_meet : iter 22 3546514 = iter 22 31918625 := by
  decide +kernel
/-- Cell 2 at j = 1539: u = 7 + 1539*8 = 12319, B = 7095826, arrivals 145/237. -/
theorem cell2_arrivals :
    iter 145 7095826 = 1 ∧ iter 237 63862433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7095826 ↔ P 63862433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 236, value 2. -/
theorem cell2_meet : iter 236 7095826 = iter 236 63862433 := by
  decide +kernel
/-- Cell 3 at j = 1539: u = 11 + 1539*16 = 24635, B = 14189842, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 14189842 = 1 ∧ iter 84 127708577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14189842 ↔ P 127708577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 4277. -/
theorem cell3_meet : iter 64 14189842 = iter 64 127708577 := by
  decide +kernel
/-- Cell 4 at j = 1539: u = 19 + 1539*32 = 49267, B = 28377874, arrivals 109/109. -/
theorem cell4_arrivals :
    iter 109 28377874 = 1 ∧ iter 109 255400865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28377874 ↔ P 255400865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 719939. -/
theorem cell4_meet : iter 37 28377874 = iter 37 255400865 := by
  decide +kernel
/-- Cell 5 at j = 1539: u = 3 + 1539*64 = 98499, B = 56735506, arrivals 64/175. -/
theorem cell5_arrivals :
    iter 64 56735506 = 1 ∧ iter 175 510619553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56735506 ↔ P 510619553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56735506 ≠ iter k 510619553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1539: u = 99 + 1539*128 = 197091, B = 113524498, arrivals 206/119. -/
theorem cell6_arrivals :
    iter 206 113524498 = 1 ∧ iter 119 1021720481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113524498 ↔ P 1021720481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113524498 ≠ iter k 1021720481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1539: u = 35 + 1539*256 = 394019, B = 226955026, arrivals 93/188. -/
theorem cell7_arrivals :
    iter 93 226955026 = 1 ∧ iter 188 2042595233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226955026 ↔ P 2042595233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 226955026 ≠ iter k 2042595233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1539: u = 419 + 1539*512 = 788387, B = 454110994, arrivals 151/197. -/
theorem cell8_arrivals :
    iter 151 454110994 = 1 ∧ iter 197 4086998945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454110994 ↔ P 4086998945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 196, value 2. -/
theorem cell8_meet : iter 196 454110994 = iter 196 4086998945 := by
  decide +kernel
/-- Cell 9 at j = 1539: u = 675 + 1539*1024 = 1576611, B = 908128018, arrivals 174/90. -/
theorem cell9_arrivals :
    iter 174 908128018 = 1 ∧ iter 90 8173152161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908128018 ↔ P 8173152161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 908128018 = iter 173 8173152161 := by
  decide +kernel
/-- Cell 10 at j = 1539: u = 163 + 1539*2048 = 3152035, B = 1815572242, arrivals 191/91. -/
theorem cell10_arrivals :
    iter 191 1815572242 = 1 ∧ iter 91 16340150177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1815572242 ↔ P 16340150177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 1815572242 = iter 190 16340150177 := by
  decide +kernel
/-- Cell 11 at j = 1539: u = 1187 + 1539*4096 = 6304931, B = 3631640338, arrivals 284/176. -/
theorem cell11_arrivals :
    iter 284 3631640338 = 1 ∧ iter 176 32684763041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3631640338 ↔ P 32684763041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 283, value 2. -/
theorem cell11_meet : iter 283 3631640338 = iter 283 32684763041 := by
  decide +kernel
/-- Cell 12 at j = 1539: u = 7331 + 1539*8192 = 12614819, B = 7266135826, arrivals 109/109. -/
theorem cell12_arrivals :
    iter 109 7266135826 = 1 ∧ iter 109 65395222433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7266135826 ↔ P 65395222433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 103, value 20. -/
theorem cell12_meet : iter 103 7266135826 = iter 103 65395222433 := by
  decide +kernel
/-- Cell 13 at j = 1539: u = 3235 + 1539*16384 = 25218211, B = 14525689618, arrivals 194/194. -/
theorem cell13_arrivals :
    iter 194 14525689618 = 1 ∧ iter 194 130731206561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14525689618 ↔ P 130731206561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 26714. -/
theorem cell13_meet : iter 130 14525689618 = iter 130 130731206561 := by
  decide +kernel
/-- Cell 14 at j = 1539: u = 11427 + 1539*32768 = 50441379, B = 29054234386, arrivals 222/176. -/
theorem cell14_arrivals :
    iter 222 29054234386 = 1 ∧ iter 176 261488109473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29054234386 ↔ P 261488109473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 29054234386 = iter 221 261488109473 := by
  decide +kernel
/-- Cell 16 at j = 1539: u = 27811 + 1539*131072 = 201747619, B = 116206628626, arrivals 224/224. -/
theorem cell16_arrivals :
    iter 224 116206628626 = 1 ∧ iter 224 1045859657633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116206628626 ↔ P 1045859657633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 36893198. -/
theorem cell16_meet : iter 56 116206628626 = iter 56 1045859657633 := by
  decide +kernel
/-- Cell 17 at j = 1539: u = 224419 + 1539*262144 = 403664035, B = 232510484242, arrivals 130/114. -/
theorem cell17_arrivals :
    iter 130 232510484242 = 1 ∧ iter 114 2092594358177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232510484242 ↔ P 2092594358177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 129, value 2. -/
theorem cell17_meet : iter 129 232510484242 = iter 129 2092594358177 := by
  decide +kernel
/-- Cell 18 at j = 1539: u = 93347 + 1539*524288 = 806972579, B = 464816205586, arrivals 123/123. -/
theorem cell18_arrivals :
    iter 123 464816205586 = 1 ∧ iter 123 4183345850273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464816205586 ↔ P 4183345850273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 72056. -/
theorem cell18_meet : iter 67 464816205586 = iter 67 4183345850273 := by
  decide +kernel
/-- Cell 28 at j = 1539: u = 409824419 + 1539*452984832 = 697553480867, B = 401790804979474, arrivals 188/277. -/
theorem cell28_arrivals :
    iter 188 401790804979474 = 1 ∧ iter 277 3616117244815265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401790804979474 ↔ P 3616117244815265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 401790804979474 ≠ iter k 3616117244815265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1539: [0, 5, 6, 7, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1773010 ≠ iter k 15957089 ∧
    iter k 56735506 ≠ iter k 510619553 ∧
    iter k 113524498 ≠ iter k 1021720481 ∧
    iter k 226955026 ≠ iter k 2042595233 ∧
    iter k 401790804979474 ≠ iter k 3616117244815265 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1539
