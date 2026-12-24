set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2084.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2084, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2084 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2084.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2084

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










/-- Cell 0 at j = 2084: u = 0 + 2084*2 = 4168, B = 2400850, arrivals 99/164. -/
theorem cell0_arrivals :
    iter 99 2400850 = 1 ∧ iter 164 21607649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2400850 ↔ P 21607649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2400850 ≠ iter k 21607649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2084: u = 1 + 2084*4 = 8337, B = 4802194, arrivals 81/127. -/
theorem cell1_arrivals :
    iter 81 4802194 = 1 ∧ iter 127 43219745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4802194 ↔ P 43219745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4802194 = iter 126 43219745 := by
  decide +kernel
/-- Cell 2 at j = 2084: u = 7 + 2084*8 = 16679, B = 9607186, arrivals 66/166. -/
theorem cell2_arrivals :
    iter 66 9607186 = 1 ∧ iter 166 86464673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9607186 ↔ P 86464673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9607186 = iter 165 86464673 := by
  decide +kernel
/-- Cell 3 at j = 2084: u = 11 + 2084*16 = 33355, B = 19212562, arrivals 175/183. -/
theorem cell3_arrivals :
    iter 175 19212562 = 1 ∧ iter 183 172913057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19212562 ↔ P 172913057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 19212562 = iter 182 172913057 := by
  decide +kernel
/-- Cell 4 at j = 2084: u = 19 + 2084*32 = 66707, B = 38423314, arrivals 176/176. -/
theorem cell4_arrivals :
    iter 176 38423314 = 1 ∧ iter 176 345809825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38423314 ↔ P 345809825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 4868444. -/
theorem cell4_meet : iter 22 38423314 = iter 22 345809825 := by
  decide +kernel
/-- Cell 5 at j = 2084: u = 3 + 2084*64 = 133379, B = 76826386, arrivals 120/85. -/
theorem cell5_arrivals :
    iter 120 76826386 = 1 ∧ iter 85 691437473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76826386 ↔ P 691437473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76826386 ≠ iter k 691437473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2084: u = 99 + 2084*128 = 266851, B = 153706258, arrivals 102/178. -/
theorem cell6_arrivals :
    iter 102 153706258 = 1 ∧ iter 178 1383356321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153706258 ↔ P 1383356321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 153706258 = iter 177 1383356321 := by
  decide +kernel
/-- Cell 7 at j = 2084: u = 35 + 2084*256 = 533539, B = 307318546, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 307318546 = 1 ∧ iter 106 2765866913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307318546 ↔ P 2765866913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30766556. -/
theorem cell7_meet : iter 16 307318546 = iter 16 2765866913 := by
  decide +kernel
/-- Cell 8 at j = 2084: u = 419 + 2084*512 = 1067427, B = 614838034, arrivals 72/72. -/
theorem cell8_arrivals :
    iter 72 614838034 = 1 ∧ iter 72 5533542305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614838034 ↔ P 5533542305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 121862. -/
theorem cell8_meet : iter 44 614838034 = iter 44 5533542305 := by
  decide +kernel
/-- Cell 9 at j = 2084: u = 675 + 2084*1024 = 2134691, B = 1229582098, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1229582098 = 1 ∧ iter 162 11066238881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229582098 ↔ P 11066238881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 2775944. -/
theorem cell9_meet : iter 50 1229582098 = iter 50 11066238881 := by
  decide +kernel
/-- Cell 10 at j = 2084: u = 163 + 2084*2048 = 4268195, B = 2458480402, arrivals 144/106. -/
theorem cell10_arrivals :
    iter 144 2458480402 = 1 ∧ iter 106 22126323617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2458480402 ↔ P 22126323617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2458480402 = iter 143 22126323617 := by
  decide +kernel
/-- Cell 11 at j = 2084: u = 1187 + 2084*4096 = 8537251, B = 4917456658, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 4917456658 = 1 ∧ iter 126 44257109921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4917456658 ↔ P 44257109921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 77883545. -/
theorem cell11_meet : iter 25 4917456658 = iter 25 44257109921 := by
  decide +kernel
/-- Cell 12 at j = 2084: u = 7331 + 2084*8192 = 17079459, B = 9837768466, arrivals 165/176. -/
theorem cell12_arrivals :
    iter 165 9837768466 = 1 ∧ iter 176 88539916193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9837768466 ↔ P 88539916193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9837768466 ≠ iter k 88539916193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2084: u = 3235 + 2084*16384 = 34147491, B = 19668954898, arrivals 112/277. -/
theorem cell13_arrivals :
    iter 112 19668954898 = 1 ∧ iter 277 177020594081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19668954898 ↔ P 177020594081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19668954898 ≠ iter k 177020594081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2084: u = 11427 + 2084*32768 = 68299939, B = 39340764946, arrivals 178/162. -/
theorem cell14_arrivals :
    iter 178 39340764946 = 1 ∧ iter 162 354066884513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39340764946 ↔ P 354066884513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 39340764946 = iter 177 354066884513 := by
  decide +kernel
/-- Cell 16 at j = 2084: u = 27811 + 2084*131072 = 273181859, B = 157352750866, arrivals 150/215. -/
theorem cell16_arrivals :
    iter 150 157352750866 = 1 ∧ iter 215 1416174757793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157352750866 ↔ P 1416174757793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 157352750866 ≠ iter k 1416174757793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2084: u = 224419 + 2084*262144 = 546532515, B = 314802728722, arrivals 116/300. -/
theorem cell17_arrivals :
    iter 116 314802728722 = 1 ∧ iter 300 2833224558497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314802728722 ↔ P 2833224558497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 299, value 2. -/
theorem cell17_meet : iter 299 314802728722 = iter 299 2833224558497 := by
  decide +kernel
/-- Cell 18 at j = 2084: u = 93347 + 2084*524288 = 1092709539, B = 629400694546, arrivals 117/117. -/
theorem cell18_arrivals :
    iter 117 629400694546 = 1 ∧ iter 117 5664606250913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629400694546 ↔ P 5664606250913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 30872. -/
theorem cell18_meet : iter 75 629400694546 = iter 75 5664606250913 := by
  decide +kernel
/-- Cell 28 at j = 2084: u = 409824419 + 2084*452984832 = 944430214307, B = 543991803440914, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 543991803440914 = 1 ∧ iter 195 4895926230968225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543991803440914 ↔ P 4895926230968225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 215639162720. -/
theorem cell28_meet : iter 43 543991803440914 = iter 43 4895926230968225 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2084: [0, 5, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2400850 ≠ iter k 21607649 ∧
    iter k 76826386 ≠ iter k 691437473 ∧
    iter k 9837768466 ≠ iter k 88539916193 ∧
    iter k 19668954898 ≠ iter k 177020594081 ∧
    iter k 157352750866 ≠ iter k 1416174757793 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2084
