set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2748.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2748, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2748 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2748.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2748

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










/-- Cell 0 at j = 2748: u = 0 + 2748*2 = 5496, B = 3165778, arrivals 71/139. -/
theorem cell0_arrivals :
    iter 71 3165778 = 1 ∧ iter 139 28492001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3165778 ↔ P 28492001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 3165778 = iter 138 28492001 := by
  decide +kernel
/-- Cell 1 at j = 2748: u = 1 + 2748*4 = 10993, B = 6332050, arrivals 72/118. -/
theorem cell1_arrivals :
    iter 72 6332050 = 1 ∧ iter 118 56988449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6332050 ↔ P 56988449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6332050 = iter 117 56988449 := by
  decide +kernel
/-- Cell 2 at j = 2748: u = 7 + 2748*8 = 21991, B = 12666898, arrivals 119/92. -/
theorem cell2_arrivals :
    iter 119 12666898 = 1 ∧ iter 92 114002081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12666898 ↔ P 114002081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12666898 ≠ iter k 114002081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2748: u = 11 + 2748*16 = 43979, B = 25331986, arrivals 177/150. -/
theorem cell3_arrivals :
    iter 177 25331986 = 1 ∧ iter 150 227987873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25331986 ↔ P 227987873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25331986 ≠ iter k 227987873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2748: u = 19 + 2748*32 = 87955, B = 50662162, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 50662162 = 1 ∧ iter 75 455959457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50662162 ↔ P 455959457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 169256. -/
theorem cell4_meet : iter 32 50662162 = iter 32 455959457 := by
  decide +kernel
/-- Cell 5 at j = 2748: u = 3 + 2748*64 = 175875, B = 101304082, arrivals 217/76. -/
theorem cell5_arrivals :
    iter 217 101304082 = 1 ∧ iter 76 911736737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101304082 ↔ P 911736737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101304082 ≠ iter k 911736737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2748: u = 99 + 2748*128 = 351843, B = 202661650, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 202661650 = 1 ∧ iter 107 1823954849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202661650 ↔ P 1823954849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 8559443. -/
theorem cell6_meet : iter 22 202661650 = iter 22 1823954849 := by
  decide +kernel
/-- Cell 7 at j = 2748: u = 35 + 2748*256 = 703523, B = 405229330, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 405229330 = 1 ∧ iter 124 3647063969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405229330 ↔ P 3647063969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40568690. -/
theorem cell7_meet : iter 16 405229330 = iter 16 3647063969 := by
  decide +kernel
/-- Cell 8 at j = 2748: u = 419 + 2748*512 = 1407395, B = 810659602, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 810659602 = 1 ∧ iter 93 7295936417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810659602 ↔ P 7295936417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 1805537. -/
theorem cell8_meet : iter 31 810659602 = iter 31 7295936417 := by
  decide +kernel
/-- Cell 9 at j = 2748: u = 675 + 2748*1024 = 2814627, B = 1621225234, arrivals 191/194. -/
theorem cell9_arrivals :
    iter 191 1621225234 = 1 ∧ iter 194 14591027105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1621225234 ↔ P 14591027105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1621225234 ≠ iter k 14591027105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2748: u = 163 + 2748*2048 = 5628067, B = 3241766674, arrivals 81/165. -/
theorem cell10_arrivals :
    iter 81 3241766674 = 1 ∧ iter 165 29175900065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3241766674 ↔ P 29175900065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3241766674 = iter 164 29175900065 := by
  decide +kernel
/-- Cell 11 at j = 2748: u = 1187 + 2748*4096 = 11256995, B = 6484029202, arrivals 147/96. -/
theorem cell11_arrivals :
    iter 147 6484029202 = 1 ∧ iter 96 58356262817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6484029202 ↔ P 58356262817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6484029202 ≠ iter k 58356262817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2748: u = 7331 + 2748*8192 = 22518947, B = 12970913554, arrivals 129/289. -/
theorem cell12_arrivals :
    iter 129 12970913554 = 1 ∧ iter 289 116738221985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12970913554 ↔ P 116738221985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 288, value 2. -/
theorem cell12_meet : iter 288 12970913554 = iter 288 116738221985 := by
  decide +kernel
/-- Cell 13 at j = 2748: u = 3235 + 2748*16384 = 45026467, B = 25935245074, arrivals 187/149. -/
theorem cell13_arrivals :
    iter 187 25935245074 = 1 ∧ iter 149 233417205665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25935245074 ↔ P 233417205665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 25935245074 = iter 186 233417205665 := by
  decide +kernel
/-- Cell 14 at j = 2748: u = 11427 + 2748*32768 = 90057891, B = 51873345298, arrivals 283/283. -/
theorem cell14_arrivals :
    iter 283 51873345298 = 1 ∧ iter 283 466860107681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51873345298 ↔ P 466860107681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 231069143. -/
theorem cell14_meet : iter 30 51873345298 = iter 30 466860107681 := by
  decide +kernel
/-- Cell 16 at j = 2748: u = 27811 + 2748*131072 = 360213667, B = 207483072274, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 207483072274 = 1 ∧ iter 171 1867347650465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207483072274 ↔ P 1867347650465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 462115325. -/
theorem cell16_meet : iter 31 207483072274 = iter 31 1867347650465 := by
  decide +kernel
/-- Cell 17 at j = 2748: u = 224419 + 2748*262144 = 720596131, B = 415063371538, arrivals 134/164. -/
theorem cell17_arrivals :
    iter 134 415063371538 = 1 ∧ iter 164 3735570343841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415063371538 ↔ P 3735570343841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 415063371538 = iter 163 3735570343841 := by
  decide +kernel
/-- Cell 18 at j = 2748: u = 93347 + 2748*524288 = 1440836771, B = 829921980178, arrivals 135/211. -/
theorem cell18_arrivals :
    iter 135 829921980178 = 1 ∧ iter 211 7469297821601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829921980178 ↔ P 7469297821601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 829921980178 = iter 210 7469297821601 := by
  decide +kernel
/-- Cell 28 at j = 2748: u = 409824419 + 2748*452984832 = 1245212142755, B = 717242194226962, arrivals 365/224. -/
theorem cell28_arrivals :
    iter 365 717242194226962 = 1 ∧ iter 224 6455179748042657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717242194226962 ↔ P 6455179748042657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 717242194226962 ≠ iter k 6455179748042657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2748: [2, 3, 5, 9, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12666898 ≠ iter k 114002081 ∧
    iter k 25331986 ≠ iter k 227987873 ∧
    iter k 101304082 ≠ iter k 911736737 ∧
    iter k 1621225234 ≠ iter k 14591027105 ∧
    iter k 6484029202 ≠ iter k 58356262817 ∧
    iter k 717242194226962 ≠ iter k 6455179748042657 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2748
