set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4088.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4088, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4088 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4088.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4088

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










/-- Cell 0 at j = 4088: u = 0 + 4088*2 = 8176, B = 4709458, arrivals 119/70. -/
theorem cell0_arrivals :
    iter 119 4709458 = 1 ∧ iter 70 42385121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4709458 ↔ P 42385121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4709458 ≠ iter k 42385121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4088: u = 1 + 4088*4 = 16353, B = 9419410, arrivals 147/90. -/
theorem cell1_arrivals :
    iter 147 9419410 = 1 ∧ iter 90 84774689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9419410 ↔ P 84774689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9419410 ≠ iter k 84774689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4088: u = 7 + 4088*8 = 32711, B = 18841618, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 18841618 = 1 ∧ iter 148 169574561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18841618 ↔ P 169574561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 2396. -/
theorem cell2_meet : iter 70 18841618 = iter 70 169574561 := by
  decide +kernel
/-- Cell 3 at j = 4088: u = 11 + 4088*16 = 65419, B = 37681426, arrivals 176/149. -/
theorem cell3_arrivals :
    iter 176 37681426 = 1 ∧ iter 149 339132833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37681426 ↔ P 339132833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37681426 ≠ iter k 339132833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4088: u = 19 + 4088*32 = 130835, B = 75361042, arrivals 74/150. -/
theorem cell4_arrivals :
    iter 74 75361042 = 1 ∧ iter 150 678249377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75361042 ↔ P 678249377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 75361042 = iter 149 678249377 := by
  decide +kernel
/-- Cell 5 at j = 4088: u = 3 + 4088*64 = 261635, B = 150701842, arrivals 235/94. -/
theorem cell5_arrivals :
    iter 235 150701842 = 1 ∧ iter 94 1356316577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150701842 ↔ P 1356316577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150701842 ≠ iter k 1356316577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4088: u = 99 + 4088*128 = 523363, B = 301457170, arrivals 95/144. -/
theorem cell6_arrivals :
    iter 95 301457170 = 1 ∧ iter 144 2713114529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301457170 ↔ P 2713114529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 301457170 ≠ iter k 2713114529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4088: u = 35 + 4088*256 = 1046563, B = 602820370, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 602820370 = 1 ∧ iter 153 5425383329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602820370 ↔ P 5425383329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60350105. -/
theorem cell7_meet : iter 16 602820370 = iter 16 5425383329 := by
  decide +kernel
/-- Cell 8 at j = 4088: u = 419 + 4088*512 = 2093475, B = 1205841682, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1205841682 = 1 ∧ iter 135 10852575137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205841682 ↔ P 10852575137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 90540245. -/
theorem cell8_meet : iter 18 1205841682 = iter 18 10852575137 := by
  decide +kernel
/-- Cell 9 at j = 4088: u = 675 + 4088*1024 = 4186787, B = 2411589394, arrivals 174/182. -/
theorem cell9_arrivals :
    iter 174 2411589394 = 1 ∧ iter 182 21704304545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2411589394 ↔ P 21704304545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 2411589394 = iter 181 21704304545 := by
  decide +kernel
/-- Cell 10 at j = 4088: u = 163 + 4088*2048 = 8372387, B = 4822494994, arrivals 156/137. -/
theorem cell10_arrivals :
    iter 156 4822494994 = 1 ∧ iter 137 43402454945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4822494994 ↔ P 43402454945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4822494994 ≠ iter k 43402454945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4088: u = 1187 + 4088*4096 = 16745635, B = 9645485842, arrivals 176/138. -/
theorem cell11_arrivals :
    iter 176 9645485842 = 1 ∧ iter 138 86809372577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9645485842 ↔ P 86809372577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9645485842 = iter 175 86809372577 := by
  decide +kernel
/-- Cell 12 at j = 4088: u = 7331 + 4088*8192 = 33496227, B = 19293826834, arrivals 185/158. -/
theorem cell12_arrivals :
    iter 185 19293826834 = 1 ∧ iter 158 173644441505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19293826834 ↔ P 173644441505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19293826834 ≠ iter k 173644441505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4088: u = 3235 + 4088*16384 = 66981027, B = 38581071634, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 38581071634 = 1 ∧ iter 167 347229644705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38581071634 ↔ P 347229644705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 1242983. -/
theorem cell13_meet : iter 91 38581071634 = iter 91 347229644705 := by
  decide +kernel
/-- Cell 14 at j = 4088: u = 11427 + 4088*32768 = 133967011, B = 77164998418, arrivals 160/103. -/
theorem cell14_arrivals :
    iter 160 77164998418 = 1 ∧ iter 103 694484985761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77164998418 ↔ P 694484985761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77164998418 ≠ iter k 694484985761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4088: u = 27811 + 4088*131072 = 535850147, B = 308649684754, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 308649684754 = 1 ∧ iter 170 2777847162785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308649684754 ↔ P 2777847162785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 244698392. -/
theorem cell16_meet : iter 42 308649684754 = iter 42 2777847162785 := by
  decide +kernel
/-- Cell 17 at j = 4088: u = 224419 + 4088*262144 = 1071869091, B = 617396596498, arrivals 155/163. -/
theorem cell17_arrivals :
    iter 155 617396596498 = 1 ∧ iter 163 5556569368481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617396596498 ↔ P 5556569368481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 617396596498 = iter 162 5556569368481 := by
  decide +kernel
/-- Cell 18 at j = 4088: u = 93347 + 4088*524288 = 2143382691, B = 1234588430098, arrivals 107/164. -/
theorem cell18_arrivals :
    iter 107 1234588430098 = 1 ∧ iter 164 11111295870881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234588430098 ↔ P 11111295870881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1234588430098 ≠ iter k 11111295870881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4088: u = 409824419 + 4088*452984832 = 1852211817635, B = 1066874006957842, arrivals 169/261. -/
theorem cell28_arrivals :
    iter 169 1066874006957842 = 1 ∧ iter 261 9601866062620577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066874006957842 ↔ P 9601866062620577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1066874006957842 = iter 260 9601866062620577 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4088: [0, 1, 3, 5, 6, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4709458 ≠ iter k 42385121 ∧
    iter k 9419410 ≠ iter k 84774689 ∧
    iter k 37681426 ≠ iter k 339132833 ∧
    iter k 150701842 ≠ iter k 1356316577 ∧
    iter k 301457170 ≠ iter k 2713114529 ∧
    iter k 4822494994 ≠ iter k 43402454945 ∧
    iter k 19293826834 ≠ iter k 173644441505 ∧
    iter k 77164998418 ≠ iter k 694484985761 ∧
    iter k 1234588430098 ≠ iter k 11111295870881 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4088
