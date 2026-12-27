set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1700.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1700, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1700 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1700.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1700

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










/-- Cell 0 at j = 1700: u = 0 + 1700*2 = 3400, B = 1958482, arrivals 121/102. -/
theorem cell0_arrivals :
    iter 121 1958482 = 1 ∧ iter 102 17626337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1958482 ↔ P 17626337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1958482 ≠ iter k 17626337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1700: u = 1 + 1700*4 = 6801, B = 3917458, arrivals 122/141. -/
theorem cell1_arrivals :
    iter 122 3917458 = 1 ∧ iter 141 35257121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3917458 ↔ P 35257121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3917458 ≠ iter k 35257121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1700: u = 7 + 1700*8 = 13607, B = 7837714, arrivals 123/85. -/
theorem cell2_arrivals :
    iter 123 7837714 = 1 ∧ iter 85 70539425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7837714 ↔ P 70539425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 7837714 = iter 122 70539425 := by
  decide +kernel
/-- Cell 3 at j = 1700: u = 11 + 1700*16 = 27211, B = 15673618, arrivals 162/105. -/
theorem cell3_arrivals :
    iter 162 15673618 = 1 ∧ iter 105 141062561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15673618 ↔ P 141062561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15673618 ≠ iter k 141062561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1700: u = 19 + 1700*32 = 54419, B = 31345426, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 31345426 = 1 ∧ iter 106 282108833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31345426 ↔ P 282108833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 1765172. -/
theorem cell4_meet : iter 20 31345426 = iter 20 282108833 := by
  decide +kernel
/-- Cell 5 at j = 1700: u = 3 + 1700*64 = 108803, B = 62670610, arrivals 210/145. -/
theorem cell5_arrivals :
    iter 210 62670610 = 1 ∧ iter 145 564035489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62670610 ↔ P 564035489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 62670610 ≠ iter k 564035489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1700: u = 99 + 1700*128 = 217699, B = 125394706, arrivals 127/108. -/
theorem cell6_arrivals :
    iter 127 125394706 = 1 ∧ iter 108 1128552353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125394706 ↔ P 1128552353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125394706 ≠ iter k 1128552353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1700: u = 35 + 1700*256 = 435235, B = 250695442, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 250695442 = 1 ∧ iter 139 2256258977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250695442 ↔ P 2256258977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25097852. -/
theorem cell7_meet : iter 16 250695442 = iter 16 2256258977 := by
  decide +kernel
/-- Cell 8 at j = 1700: u = 419 + 1700*512 = 870819, B = 501591826, arrivals 110/72. -/
theorem cell8_arrivals :
    iter 110 501591826 = 1 ∧ iter 72 4514326433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501591826 ↔ P 4514326433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 109, value 2. -/
theorem cell8_meet : iter 109 501591826 = iter 109 4514326433 := by
  decide +kernel
/-- Cell 9 at j = 1700: u = 675 + 1700*1024 = 1741475, B = 1003089682, arrivals 122/222. -/
theorem cell9_arrivals :
    iter 122 1003089682 = 1 ∧ iter 222 9027807137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003089682 ↔ P 9027807137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 1003089682 = iter 221 9027807137 := by
  decide +kernel
/-- Cell 10 at j = 1700: u = 163 + 1700*2048 = 3481763, B = 2005495570, arrivals 131/215. -/
theorem cell10_arrivals :
    iter 131 2005495570 = 1 ∧ iter 215 18049460129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2005495570 ↔ P 18049460129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 2005495570 = iter 214 18049460129 := by
  decide +kernel
/-- Cell 11 at j = 1700: u = 1187 + 1700*4096 = 6964387, B = 4011486994, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 4011486994 = 1 ∧ iter 113 36103382945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4011486994 ↔ P 36103382945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 63534638. -/
theorem cell11_meet : iter 25 4011486994 = iter 25 36103382945 := by
  decide +kernel
/-- Cell 12 at j = 1700: u = 7331 + 1700*8192 = 13933731, B = 8025829138, arrivals 171/236. -/
theorem cell12_arrivals :
    iter 171 8025829138 = 1 ∧ iter 236 72232462241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8025829138 ↔ P 72232462241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8025829138 ≠ iter k 72232462241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1700: u = 3235 + 1700*16384 = 27856035, B = 16045076242, arrivals 115/145. -/
theorem cell13_arrivals :
    iter 115 16045076242 = 1 ∧ iter 145 144405686177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16045076242 ↔ P 144405686177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 2. -/
theorem cell13_meet : iter 144 16045076242 = iter 144 144405686177 := by
  decide +kernel
/-- Cell 14 at j = 1700: u = 11427 + 1700*32768 = 55717027, B = 32093007634, arrivals 192/219. -/
theorem cell14_arrivals :
    iter 192 32093007634 = 1 ∧ iter 219 288837068705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32093007634 ↔ P 288837068705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32093007634 ≠ iter k 288837068705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1700: u = 27811 + 1700*131072 = 222850211, B = 128361721618, arrivals 221/202. -/
theorem cell16_arrivals :
    iter 221 128361721618 = 1 ∧ iter 202 1155255494561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128361721618 ↔ P 1155255494561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 128361721618 ≠ iter k 1155255494561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1700: u = 224419 + 1700*262144 = 445869219, B = 256820670226, arrivals 138/222. -/
theorem cell17_arrivals :
    iter 138 256820670226 = 1 ∧ iter 222 2311386032033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256820670226 ↔ P 2311386032033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 256820670226 = iter 221 2311386032033 := by
  decide +kernel
/-- Cell 18 at j = 1700: u = 93347 + 1700*524288 = 891382947, B = 513436577554, arrivals 223/169. -/
theorem cell18_arrivals :
    iter 223 513436577554 = 1 ∧ iter 169 4620929197985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513436577554 ↔ P 4620929197985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 513436577554 = iter 222 4620929197985 := by
  decide +kernel
/-- Cell 28 at j = 1700: u = 409824419 + 1700*452984832 = 770484038819, B = 443798806359826, arrivals 228/155. -/
theorem cell28_arrivals :
    iter 228 443798806359826 = 1 ∧ iter 155 3994189257238433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443798806359826 ↔ P 3994189257238433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 443798806359826 ≠ iter k 3994189257238433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1700: [0, 1, 3, 5, 6, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1958482 ≠ iter k 17626337 ∧
    iter k 3917458 ≠ iter k 35257121 ∧
    iter k 15673618 ≠ iter k 141062561 ∧
    iter k 62670610 ≠ iter k 564035489 ∧
    iter k 125394706 ≠ iter k 1128552353 ∧
    iter k 8025829138 ≠ iter k 72232462241 ∧
    iter k 32093007634 ≠ iter k 288837068705 ∧
    iter k 128361721618 ≠ iter k 1155255494561 ∧
    iter k 443798806359826 ≠ iter k 3994189257238433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1700
