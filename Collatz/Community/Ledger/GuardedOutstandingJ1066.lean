set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1066.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1066, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1066 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1066.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1066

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










/-- Cell 0 at j = 1066: u = 0 + 1066*2 = 2132, B = 1228114, arrivals 87/133. -/
theorem cell0_arrivals :
    iter 87 1228114 = 1 ∧ iter 133 11053025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228114 ↔ P 11053025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 1228114 = iter 132 11053025 := by
  decide +kernel
/-- Cell 1 at j = 1066: u = 1 + 1066*4 = 4265, B = 2456722, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 2456722 = 1 ∧ iter 88 22110497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2456722 ↔ P 22110497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 5924. -/
theorem cell1_meet : iter 61 2456722 = iter 61 22110497 := by
  decide +kernel
/-- Cell 2 at j = 1066: u = 7 + 1066*8 = 8535, B = 4916242, arrivals 62/146. -/
theorem cell2_arrivals :
    iter 62 4916242 = 1 ∧ iter 146 44246177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4916242 ↔ P 44246177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 4916242 = iter 145 44246177 := by
  decide +kernel
/-- Cell 3 at j = 1066: u = 11 + 1066*16 = 17067, B = 9830674, arrivals 90/90. -/
theorem cell3_arrivals :
    iter 90 9830674 = 1 ∧ iter 90 88476065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9830674 ↔ P 88476065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 112358. -/
theorem cell3_meet : iter 54 9830674 = iter 54 88476065 := by
  decide +kernel
/-- Cell 4 at j = 1066: u = 19 + 1066*32 = 34131, B = 19659538, arrivals 110/148. -/
theorem cell4_arrivals :
    iter 110 19659538 = 1 ∧ iter 148 176935841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19659538 ↔ P 176935841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 19659538 = iter 147 176935841 := by
  decide +kernel
/-- Cell 5 at j = 1066: u = 3 + 1066*64 = 68227, B = 39298834, arrivals 100/138. -/
theorem cell5_arrivals :
    iter 100 39298834 = 1 ∧ iter 138 353689505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39298834 ↔ P 353689505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 39298834 = iter 137 353689505 := by
  decide +kernel
/-- Cell 6 at j = 1066: u = 99 + 1066*128 = 136547, B = 78651154, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 78651154 = 1 ∧ iter 139 707860385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78651154 ↔ P 707860385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 6643685. -/
theorem cell6_meet : iter 21 78651154 = iter 21 707860385 := by
  decide +kernel
/-- Cell 7 at j = 1066: u = 35 + 1066*256 = 272931, B = 157208338, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 157208338 = 1 ∧ iter 94 1414875041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157208338 ↔ P 1414875041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 1867421. -/
theorem cell7_meet : iter 27 157208338 = iter 27 1414875041 := by
  decide +kernel
/-- Cell 8 at j = 1066: u = 419 + 1066*512 = 546211, B = 314617618, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 314617618 = 1 ∧ iter 117 2831558561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314617618 ↔ P 2831558561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 79727510. -/
theorem cell8_meet : iter 21 314617618 = iter 21 2831558561 := by
  decide +kernel
/-- Cell 9 at j = 1066: u = 675 + 1066*1024 = 1092259, B = 629141266, arrivals 207/96. -/
theorem cell9_arrivals :
    iter 207 629141266 = 1 ∧ iter 96 5662271393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629141266 ↔ P 5662271393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 629141266 ≠ iter k 5662271393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1066: u = 163 + 1066*2048 = 2183331, B = 1257598738, arrivals 181/143. -/
theorem cell10_arrivals :
    iter 181 1257598738 = 1 ∧ iter 143 11318388641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257598738 ↔ P 11318388641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1257598738 = iter 180 11318388641 := by
  decide +kernel
/-- Cell 11 at j = 1066: u = 1187 + 1066*4096 = 4367523, B = 2515693330, arrivals 98/120. -/
theorem cell11_arrivals :
    iter 98 2515693330 = 1 ∧ iter 120 22641239969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2515693330 ↔ P 22641239969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 119, value 2. -/
theorem cell11_meet : iter 119 2515693330 = iter 119 22641239969 := by
  decide +kernel
/-- Cell 12 at j = 1066: u = 7331 + 1066*8192 = 8740003, B = 5034241810, arrivals 107/153. -/
theorem cell12_arrivals :
    iter 107 5034241810 = 1 ∧ iter 153 45308176289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5034241810 ↔ P 45308176289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 5034241810 = iter 152 45308176289 := by
  decide +kernel
/-- Cell 13 at j = 1066: u = 3235 + 1066*16384 = 17468579, B = 10061901586, arrivals 100/192. -/
theorem cell13_arrivals :
    iter 100 10061901586 = 1 ∧ iter 192 90557114273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10061901586 ↔ P 90557114273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 10061901586 = iter 191 90557114273 := by
  decide +kernel
/-- Cell 14 at j = 1066: u = 11427 + 1066*32768 = 34942115, B = 20126658322, arrivals 231/139. -/
theorem cell14_arrivals :
    iter 231 20126658322 = 1 ∧ iter 139 181139924897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20126658322 ↔ P 181139924897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 20126658322 = iter 230 181139924897 := by
  decide +kernel
/-- Cell 16 at j = 1066: u = 27811 + 1066*131072 = 139750563, B = 80496324370, arrivals 111/92. -/
theorem cell16_arrivals :
    iter 111 80496324370 = 1 ∧ iter 92 724466919329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80496324370 ↔ P 724466919329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 80496324370 ≠ iter k 724466919329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1066: u = 224419 + 1066*262144 = 279669923, B = 161089875730, arrivals 196/126. -/
theorem cell17_arrivals :
    iter 196 161089875730 = 1 ∧ iter 126 1449808881569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161089875730 ↔ P 1449808881569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 161089875730 = iter 195 1449808881569 := by
  decide +kernel
/-- Cell 18 at j = 1066: u = 93347 + 1066*524288 = 558984355, B = 321974988562, arrivals 151/189. -/
theorem cell18_arrivals :
    iter 151 321974988562 = 1 ∧ iter 189 2897774897057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321974988562 ↔ P 2897774897057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 321974988562 = iter 188 2897774897057 := by
  decide +kernel
/-- Cell 28 at j = 1066: u = 409824419 + 1066*452984832 = 483291655331, B = 278375993470738, arrivals 232/167. -/
theorem cell28_arrivals :
    iter 232 278375993470738 = 1 ∧ iter 167 2505383941236641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278375993470738 ↔ P 2505383941236641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 278375993470738 ≠ iter k 2505383941236641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1066: [9, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 629141266 ≠ iter k 5662271393 ∧
    iter k 80496324370 ≠ iter k 724466919329 ∧
    iter k 278375993470738 ≠ iter k 2505383941236641 :=
  ⟨cell9_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1066
