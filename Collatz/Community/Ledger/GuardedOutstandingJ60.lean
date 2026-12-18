set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 60.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 60, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 60 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 60.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ60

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










/-- Cell 0 at j = 60: u = 0 + 60*2 = 120, B = 69202, arrivals 113/67. -/
theorem cell0_arrivals :
    iter 113 69202 = 1 ∧ iter 67 622817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69202 ↔ P 622817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 69202 = iter 112 622817 := by
  decide +kernel
/-- Cell 1 at j = 60: u = 1 + 60*4 = 241, B = 138898, arrivals 76/179. -/
theorem cell1_arrivals :
    iter 76 138898 = 1 ∧ iter 179 1250081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138898 ↔ P 1250081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 138898 ≠ iter k 1250081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 60: u = 7 + 60*8 = 487, B = 280594, arrivals 88/50. -/
theorem cell2_arrivals :
    iter 88 280594 = 1 ∧ iter 50 2525345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280594 ↔ P 2525345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 280594 = iter 87 2525345 := by
  decide +kernel
/-- Cell 3 at j = 60: u = 11 + 60*16 = 971, B = 559378, arrivals 97/181. -/
theorem cell3_arrivals :
    iter 97 559378 = 1 ∧ iter 181 5034401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559378 ↔ P 5034401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 559378 = iter 180 5034401 := by
  decide +kernel
/-- Cell 4 at j = 60: u = 19 + 60*32 = 1939, B = 1116946, arrivals 109/90. -/
theorem cell4_arrivals :
    iter 109 1116946 = 1 ∧ iter 90 10052513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116946 ↔ P 10052513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1116946 ≠ iter k 10052513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 60: u = 3 + 60*64 = 3843, B = 2213650, arrivals 61/72. -/
theorem cell5_arrivals :
    iter 61 2213650 = 1 ∧ iter 72 19922849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2213650 ↔ P 19922849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2213650 ≠ iter k 19922849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 60: u = 99 + 60*128 = 7779, B = 4480786, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 4480786 = 1 ∧ iter 100 40327073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4480786 ↔ P 40327073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 283871. -/
theorem cell6_meet : iter 23 4480786 = iter 23 40327073 := by
  decide +kernel
/-- Cell 7 at j = 60: u = 35 + 60*256 = 15395, B = 8867602, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 8867602 = 1 ∧ iter 139 79808417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8867602 ↔ P 79808417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 887762. -/
theorem cell7_meet : iter 16 8867602 = iter 16 79808417 := by
  decide +kernel
/-- Cell 8 at j = 60: u = 419 + 60*512 = 31139, B = 17936146, arrivals 94/167. -/
theorem cell8_arrivals :
    iter 94 17936146 = 1 ∧ iter 167 161425313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17936146 ↔ P 161425313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 17936146 ≠ iter k 161425313 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 60: u = 675 + 60*1024 = 62115, B = 35778322, arrivals 84/65. -/
theorem cell9_arrivals :
    iter 84 35778322 = 1 ∧ iter 65 322004897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35778322 ↔ P 322004897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 35778322 ≠ iter k 322004897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 60: u = 163 + 60*2048 = 123043, B = 70872850, arrivals 123/169. -/
theorem cell10_arrivals :
    iter 123 70872850 = 1 ∧ iter 169 637855649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70872850 ↔ P 637855649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 70872850 = iter 168 637855649 := by
  decide +kernel
/-- Cell 11 at j = 60: u = 1187 + 60*4096 = 246947, B = 142241554, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 142241554 = 1 ∧ iter 124 1280173985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142241554 ↔ P 1280173985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 1126424. -/
theorem cell11_meet : iter 26 142241554 = iter 26 1280173985 := by
  decide +kernel
/-- Cell 12 at j = 60: u = 7331 + 60*8192 = 498851, B = 287338258, arrivals 114/166. -/
theorem cell12_arrivals :
    iter 114 287338258 = 1 ∧ iter 166 2586044321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287338258 ↔ P 2586044321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 287338258 = iter 165 2586044321 := by
  decide +kernel
/-- Cell 13 at j = 60: u = 3235 + 60*16384 = 986275, B = 568094482, arrivals 102/102. -/
theorem cell13_arrivals :
    iter 102 568094482 = 1 ∧ iter 102 5112850337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568094482 ↔ P 5112850337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 6840254. -/
theorem cell13_meet : iter 46 568094482 = iter 46 5112850337 := by
  decide +kernel
/-- Cell 14 at j = 60: u = 11427 + 60*32768 = 1977507, B = 1139044114, arrivals 135/219. -/
theorem cell14_arrivals :
    iter 135 1139044114 = 1 ∧ iter 219 10251397025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139044114 ↔ P 10251397025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 218, value 2. -/
theorem cell14_meet : iter 218 1139044114 = iter 218 10251397025 := by
  decide +kernel
/-- Cell 16 at j = 60: u = 27811 + 60*131072 = 7892131, B = 4545867538, arrivals 121/105. -/
theorem cell16_arrivals :
    iter 121 4545867538 = 1 ∧ iter 105 40912807841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4545867538 ↔ P 40912807841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 2. -/
theorem cell16_meet : iter 120 4545867538 = iter 120 40912807841 := by
  decide +kernel
/-- Cell 17 at j = 60: u = 224419 + 60*262144 = 15953059, B = 9188962066, arrivals 111/176. -/
theorem cell17_arrivals :
    iter 111 9188962066 = 1 ∧ iter 176 82700658593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9188962066 ↔ P 82700658593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 9188962066 ≠ iter k 82700658593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 60: u = 93347 + 60*524288 = 31550627, B = 18173161234, arrivals 93/169. -/
theorem cell18_arrivals :
    iter 93 18173161234 = 1 ∧ iter 169 163558451105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18173161234 ↔ P 163558451105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 18173161234 = iter 168 163558451105 := by
  decide +kernel
/-- Cell 28 at j = 60: u = 409824419 + 60*452984832 = 27588914339, B = 15891214659346, arrivals 174/266. -/
theorem cell28_arrivals :
    iter 174 15891214659346 = 1 ∧ iter 266 143020931934113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15891214659346 ↔ P 143020931934113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 265, value 2. -/
theorem cell28_meet : iter 265 15891214659346 = iter 265 143020931934113 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 60: [1, 4, 5, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 138898 ≠ iter k 1250081 ∧
    iter k 1116946 ≠ iter k 10052513 ∧
    iter k 2213650 ≠ iter k 19922849 ∧
    iter k 17936146 ≠ iter k 161425313 ∧
    iter k 35778322 ≠ iter k 322004897 ∧
    iter k 9188962066 ≠ iter k 82700658593 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ60
