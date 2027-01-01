set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 327.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 327, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 327 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 327.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ327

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










/-- Cell 0 at j = 327: u = 0 + 327*2 = 654, B = 376786, arrivals 44/90. -/
theorem cell0_arrivals :
    iter 44 376786 = 1 ∧ iter 90 3391073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376786 ↔ P 3391073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 376786 = iter 89 3391073 := by
  decide +kernel
/-- Cell 1 at j = 327: u = 1 + 327*4 = 1309, B = 754066, arrivals 72/164. -/
theorem cell1_arrivals :
    iter 72 754066 = 1 ∧ iter 164 6786593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754066 ↔ P 6786593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 754066 = iter 163 6786593 := by
  decide +kernel
/-- Cell 2 at j = 327: u = 7 + 327*8 = 2623, B = 1510930, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 1510930 = 1 ∧ iter 92 13598369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1510930 ↔ P 13598369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 25904. -/
theorem cell2_meet : iter 55 1510930 = iter 55 13598369 := by
  decide +kernel
/-- Cell 3 at j = 327: u = 11 + 327*16 = 5243, B = 3020050, arrivals 66/120. -/
theorem cell3_arrivals :
    iter 66 3020050 = 1 ∧ iter 120 27180449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3020050 ↔ P 27180449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 3020050 = iter 119 27180449 := by
  decide +kernel
/-- Cell 4 at j = 327: u = 19 + 327*32 = 10483, B = 6038290, arrivals 175/113. -/
theorem cell4_arrivals :
    iter 175 6038290 = 1 ∧ iter 113 54344609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6038290 ↔ P 54344609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 6038290 = iter 174 54344609 := by
  decide +kernel
/-- Cell 5 at j = 327: u = 3 + 327*64 = 20931, B = 12056338, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 12056338 = 1 ∧ iter 130 108507041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12056338 ↔ P 108507041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 367454. -/
theorem cell5_meet : iter 51 12056338 = iter 51 108507041 := by
  decide +kernel
/-- Cell 6 at j = 327: u = 99 + 327*128 = 41955, B = 24166162, arrivals 104/142. -/
theorem cell6_arrivals :
    iter 104 24166162 = 1 ∧ iter 142 217495457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24166162 ↔ P 217495457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 24166162 = iter 141 217495457 := by
  decide +kernel
/-- Cell 7 at j = 327: u = 35 + 327*256 = 83747, B = 48238354, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 48238354 = 1 ∧ iter 170 434145185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48238354 ↔ P 434145185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 152975. -/
theorem cell7_meet : iter 40 48238354 = iter 40 434145185 := by
  decide +kernel
/-- Cell 8 at j = 327: u = 419 + 327*512 = 167843, B = 96677650, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 96677650 = 1 ∧ iter 133 870098849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96677650 ↔ P 870098849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 4360331. -/
theorem cell8_meet : iter 33 96677650 = iter 33 870098849 := by
  decide +kernel
/-- Cell 9 at j = 327: u = 675 + 327*1024 = 335523, B = 193261330, arrivals 96/145. -/
theorem cell9_arrivals :
    iter 96 193261330 = 1 ∧ iter 145 1739351969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193261330 ↔ P 1739351969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 193261330 ≠ iter k 1739351969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 327: u = 163 + 327*2048 = 669859, B = 385838866, arrivals 100/154. -/
theorem cell10_arrivals :
    iter 100 385838866 = 1 ∧ iter 154 3472549793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385838866 ↔ P 3472549793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 385838866 = iter 153 3472549793 := by
  decide +kernel
/-- Cell 11 at j = 327: u = 1187 + 327*4096 = 1340579, B = 772173586, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 772173586 = 1 ∧ iter 120 6949562273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772173586 ↔ P 6949562273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 11608778. -/
theorem cell11_meet : iter 33 772173586 = iter 33 6949562273 := by
  decide +kernel
/-- Cell 12 at j = 327: u = 7331 + 327*8192 = 2686115, B = 1547202322, arrivals 175/137. -/
theorem cell12_arrivals :
    iter 175 1547202322 = 1 ∧ iter 137 13924820897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1547202322 ↔ P 13924820897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 1547202322 = iter 174 13924820897 := by
  decide +kernel
/-- Cell 13 at j = 327: u = 3235 + 327*16384 = 5360803, B = 3087822610, arrivals 138/168. -/
theorem cell13_arrivals :
    iter 138 3087822610 = 1 ∧ iter 168 27790403489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3087822610 ↔ P 27790403489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 3087822610 = iter 167 27790403489 := by
  decide +kernel
/-- Cell 14 at j = 327: u = 11427 + 327*32768 = 10726563, B = 6178500370, arrivals 185/158. -/
theorem cell14_arrivals :
    iter 185 6178500370 = 1 ∧ iter 158 55606503329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6178500370 ↔ P 55606503329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6178500370 ≠ iter k 55606503329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 327: u = 27811 + 327*131072 = 42888355, B = 24703692562, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 24703692562 = 1 ∧ iter 160 222333233057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24703692562 ↔ P 222333233057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 278544521. -/
theorem cell16_meet : iter 35 24703692562 = iter 35 222333233057 := by
  decide +kernel
/-- Cell 17 at j = 327: u = 224419 + 327*262144 = 85945507, B = 49504612114, arrivals 134/264. -/
theorem cell17_arrivals :
    iter 134 49504612114 = 1 ∧ iter 264 445541509025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49504612114 ↔ P 445541509025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 49504612114 = iter 263 445541509025 := by
  decide +kernel
/-- Cell 18 at j = 327: u = 93347 + 327*524288 = 171535523, B = 98804461330, arrivals 108/127. -/
theorem cell18_arrivals :
    iter 108 98804461330 = 1 ∧ iter 127 889240151969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98804461330 ↔ P 889240151969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 98804461330 ≠ iter k 889240151969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 327: u = 409824419 + 327*452984832 = 148535864483, B = 85556657942290, arrivals 132/232. -/
theorem cell28_arrivals :
    iter 132 85556657942290 = 1 ∧ iter 232 770009921480609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85556657942290 ↔ P 770009921480609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 85556657942290 = iter 231 770009921480609 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 327: [9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 193261330 ≠ iter k 1739351969 ∧
    iter k 6178500370 ≠ iter k 55606503329 ∧
    iter k 98804461330 ≠ iter k 889240151969 :=
  ⟨cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ327
