set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1481.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1481, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1481 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1481.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1481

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










/-- Cell 0 at j = 1481: u = 0 + 1481*2 = 2962, B = 1706194, arrivals 181/70. -/
theorem cell0_arrivals :
    iter 181 1706194 = 1 ∧ iter 70 15355745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1706194 ↔ P 15355745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1706194 ≠ iter k 15355745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1481: u = 1 + 1481*4 = 5925, B = 3412882, arrivals 87/136. -/
theorem cell1_arrivals :
    iter 87 3412882 = 1 ∧ iter 136 30715937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3412882 ↔ P 30715937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3412882 ≠ iter k 30715937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1481: u = 7 + 1481*8 = 11855, B = 6828562, arrivals 72/99. -/
theorem cell2_arrivals :
    iter 72 6828562 = 1 ∧ iter 99 61457057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6828562 ↔ P 61457057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6828562 ≠ iter k 61457057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1481: u = 11 + 1481*16 = 23707, B = 13655314, arrivals 141/100. -/
theorem cell3_arrivals :
    iter 141 13655314 = 1 ∧ iter 100 122897825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13655314 ↔ P 122897825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13655314 ≠ iter k 122897825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1481: u = 19 + 1481*32 = 47411, B = 27308818, arrivals 258/231. -/
theorem cell4_arrivals :
    iter 258 27308818 = 1 ∧ iter 231 245779361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27308818 ↔ P 245779361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27308818 ≠ iter k 245779361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1481: u = 3 + 1481*64 = 94787, B = 54597394, arrivals 94/75. -/
theorem cell5_arrivals :
    iter 94 54597394 = 1 ∧ iter 75 491376545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54597394 ↔ P 491376545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54597394 ≠ iter k 491376545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1481: u = 99 + 1481*128 = 189667, B = 109248274, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 109248274 = 1 ∧ iter 103 983234465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109248274 ↔ P 983234465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 18456464. -/
theorem cell6_meet : iter 20 109248274 = iter 20 983234465 := by
  decide +kernel
/-- Cell 7 at j = 1481: u = 35 + 1481*256 = 379171, B = 218402578, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 218402578 = 1 ∧ iter 142 1965623201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218402578 ↔ P 1965623201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 32797379. -/
theorem cell7_meet : iter 17 218402578 = iter 17 1965623201 := by
  decide +kernel
/-- Cell 8 at j = 1481: u = 419 + 1481*512 = 758691, B = 437006098, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 437006098 = 1 ∧ iter 162 3933054881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437006098 ↔ P 3933054881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 24609350. -/
theorem cell8_meet : iter 20 437006098 = iter 20 3933054881 := by
  decide +kernel
/-- Cell 9 at j = 1481: u = 675 + 1481*1024 = 1517219, B = 873918226, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 873918226 = 1 ∧ iter 106 7865264033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873918226 ↔ P 7865264033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 24606704. -/
theorem cell9_meet : iter 21 873918226 = iter 21 7865264033 := by
  decide +kernel
/-- Cell 10 at j = 1481: u = 163 + 1481*2048 = 3033251, B = 1747152658, arrivals 153/191. -/
theorem cell10_arrivals :
    iter 153 1747152658 = 1 ∧ iter 191 15724373921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1747152658 ↔ P 15724373921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 1747152658 = iter 190 15724373921 := by
  decide +kernel
/-- Cell 11 at j = 1481: u = 1187 + 1481*4096 = 6067363, B = 3494801170, arrivals 154/146. -/
theorem cell11_arrivals :
    iter 154 3494801170 = 1 ∧ iter 146 31453210529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3494801170 ↔ P 31453210529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 3494801170 = iter 153 31453210529 := by
  decide +kernel
/-- Cell 12 at j = 1481: u = 7331 + 1481*8192 = 12139683, B = 6992457490, arrivals 82/109. -/
theorem cell12_arrivals :
    iter 82 6992457490 = 1 ∧ iter 109 62932117409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6992457490 ↔ P 62932117409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6992457490 ≠ iter k 62932117409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1481: u = 3235 + 1481*16384 = 24267939, B = 13978332946, arrivals 167/151. -/
theorem cell13_arrivals :
    iter 167 13978332946 = 1 ∧ iter 151 125804996513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13978332946 ↔ P 125804996513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 13978332946 = iter 166 125804996513 := by
  decide +kernel
/-- Cell 14 at j = 1481: u = 11427 + 1481*32768 = 48540835, B = 27959521042, arrivals 241/149. -/
theorem cell14_arrivals :
    iter 241 27959521042 = 1 ∧ iter 149 251635689377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27959521042 ↔ P 251635689377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 27959521042 = iter 240 251635689377 := by
  decide +kernel
/-- Cell 16 at j = 1481: u = 27811 + 1481*131072 = 194145443, B = 111827775250, arrivals 94/94. -/
theorem cell16_arrivals :
    iter 94 111827775250 = 1 ∧ iter 94 1006449977249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111827775250 ↔ P 1006449977249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 46700192. -/
theorem cell16_meet : iter 35 111827775250 = iter 35 1006449977249 := by
  decide +kernel
/-- Cell 17 at j = 1481: u = 224419 + 1481*262144 = 388459683, B = 223752777490, arrivals 87/244. -/
theorem cell17_arrivals :
    iter 87 223752777490 = 1 ∧ iter 244 2013774997409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223752777490 ↔ P 2013774997409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 223752777490 ≠ iter k 2013774997409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1481: u = 93347 + 1481*524288 = 776563875, B = 447300792082, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 447300792082 = 1 ∧ iter 156 4025707128737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447300792082 ↔ P 4025707128737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 1073. -/
theorem cell18_meet : iter 138 447300792082 = iter 138 4025707128737 := by
  decide +kernel
/-- Cell 28 at j = 1481: u = 409824419 + 1481*452984832 = 671280360611, B = 386657487712018, arrivals 277/277. -/
theorem cell28_arrivals :
    iter 277 386657487712018 = 1 ∧ iter 277 3479917389408161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386657487712018 ↔ P 3479917389408161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 272482853627. -/
theorem cell28_meet : iter 39 386657487712018 = iter 39 3479917389408161 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1481: [0, 1, 2, 3, 4, 5, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1706194 ≠ iter k 15355745 ∧
    iter k 3412882 ≠ iter k 30715937 ∧
    iter k 6828562 ≠ iter k 61457057 ∧
    iter k 13655314 ≠ iter k 122897825 ∧
    iter k 27308818 ≠ iter k 245779361 ∧
    iter k 54597394 ≠ iter k 491376545 ∧
    iter k 6992457490 ≠ iter k 62932117409 ∧
    iter k 223752777490 ≠ iter k 2013774997409 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1481
