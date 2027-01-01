set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3124.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3124, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3124 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3124.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3124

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










/-- Cell 0 at j = 3124: u = 0 + 3124*2 = 6248, B = 3598930, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3598930 = 1 ∧ iter 95 32390369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3598930 ↔ P 32390369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 7715. -/
theorem cell0_meet : iter 58 3598930 = iter 58 32390369 := by
  decide +kernel
/-- Cell 1 at j = 3124: u = 1 + 3124*4 = 12497, B = 7198354, arrivals 148/96. -/
theorem cell1_arrivals :
    iter 148 7198354 = 1 ∧ iter 96 64785185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7198354 ↔ P 64785185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 7198354 = iter 147 64785185 := by
  decide +kernel
/-- Cell 2 at j = 3124: u = 7 + 3124*8 = 24999, B = 14399506, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14399506 = 1 ∧ iter 135 129595553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14399506 ↔ P 129595553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 47, value 7021910. -/
theorem cell2_meet : iter 47 14399506 = iter 47 129595553 := by
  decide +kernel
/-- Cell 3 at j = 3124: u = 11 + 3124*16 = 49995, B = 28797202, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 28797202 = 1 ∧ iter 150 259174817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28797202 ↔ P 259174817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 115580. -/
theorem cell3_meet : iter 46 28797202 = iter 46 259174817 := by
  decide +kernel
/-- Cell 4 at j = 3124: u = 19 + 3124*32 = 99987, B = 57592594, arrivals 67/67. -/
theorem cell4_arrivals :
    iter 67 57592594 = 1 ∧ iter 67 518333345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57592594 ↔ P 518333345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 144308. -/
theorem cell4_meet : iter 34 57592594 = iter 34 518333345 := by
  decide +kernel
/-- Cell 5 at j = 3124: u = 3 + 3124*64 = 199939, B = 115164946, arrivals 176/241. -/
theorem cell5_arrivals :
    iter 176 115164946 = 1 ∧ iter 241 1036484513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115164946 ↔ P 1036484513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115164946 ≠ iter k 1036484513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3124: u = 99 + 3124*128 = 399971, B = 230383378, arrivals 177/150. -/
theorem cell6_arrivals :
    iter 177 230383378 = 1 ∧ iter 150 2073450401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230383378 ↔ P 2073450401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 230383378 ≠ iter k 2073450401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3124: u = 35 + 3124*256 = 799779, B = 460672786, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 460672786 = 1 ∧ iter 86 4146055073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460672786 ↔ P 4146055073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46119296. -/
theorem cell7_meet : iter 16 460672786 = iter 16 4146055073 := by
  decide +kernel
/-- Cell 8 at j = 3124: u = 419 + 3124*512 = 1599907, B = 921546514, arrivals 141/103. -/
theorem cell8_arrivals :
    iter 141 921546514 = 1 ∧ iter 103 8293918625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921546514 ↔ P 8293918625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 921546514 = iter 140 8293918625 := by
  decide +kernel
/-- Cell 9 at j = 3124: u = 675 + 3124*1024 = 3199651, B = 1842999058, arrivals 115/153. -/
theorem cell9_arrivals :
    iter 115 1842999058 = 1 ∧ iter 153 16586991521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1842999058 ↔ P 16586991521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1842999058 = iter 152 16586991521 := by
  decide +kernel
/-- Cell 10 at j = 3124: u = 163 + 3124*2048 = 6398115, B = 3685314322, arrivals 124/108. -/
theorem cell10_arrivals :
    iter 124 3685314322 = 1 ∧ iter 108 33167828897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3685314322 ↔ P 33167828897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 3685314322 = iter 123 33167828897 := by
  decide +kernel
/-- Cell 11 at j = 3124: u = 1187 + 3124*4096 = 12797091, B = 7371124498, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7371124498 = 1 ∧ iter 190 66340120481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7371124498 ↔ P 66340120481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 77830112. -/
theorem cell11_meet : iter 24 7371124498 = iter 24 66340120481 := by
  decide +kernel
/-- Cell 12 at j = 3124: u = 7331 + 3124*8192 = 25599139, B = 14745104146, arrivals 99/267. -/
theorem cell12_arrivals :
    iter 99 14745104146 = 1 ∧ iter 267 132705937313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14745104146 ↔ P 132705937313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 14745104146 = iter 266 132705937313 := by
  decide +kernel
/-- Cell 13 at j = 3124: u = 3235 + 3124*16384 = 51186851, B = 29483626258, arrivals 298/192. -/
theorem cell13_arrivals :
    iter 298 29483626258 = 1 ∧ iter 192 265352636321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29483626258 ↔ P 265352636321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 297, value 2. -/
theorem cell13_meet : iter 297 29483626258 = iter 297 265352636321 := by
  decide +kernel
/-- Cell 14 at j = 3124: u = 11427 + 3124*32768 = 102378659, B = 58970107666, arrivals 250/250. -/
theorem cell14_arrivals :
    iter 250 58970107666 = 1 ∧ iter 250 530730968993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58970107666 ↔ P 530730968993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 54965. -/
theorem cell14_meet : iter 150 58970107666 = iter 150 530730968993 := by
  decide +kernel
/-- Cell 16 at j = 3124: u = 27811 + 3124*131072 = 409496739, B = 235870121746, arrivals 195/160. -/
theorem cell16_arrivals :
    iter 195 235870121746 = 1 ∧ iter 160 2122831095713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235870121746 ↔ P 2122831095713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 235870121746 ≠ iter k 2122831095713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3124: u = 224419 + 3124*262144 = 819162275, B = 471837470482, arrivals 112/150. -/
theorem cell17_arrivals :
    iter 112 471837470482 = 1 ∧ iter 150 4246537234337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471837470482 ↔ P 4246537234337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 471837470482 = iter 149 4246537234337 := by
  decide +kernel
/-- Cell 18 at j = 3124: u = 93347 + 3124*524288 = 1637969059, B = 943470178066, arrivals 162/154. -/
theorem cell18_arrivals :
    iter 162 943470178066 = 1 ∧ iter 154 8491231602593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943470178066 ↔ P 8491231602593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 943470178066 = iter 161 8491231602593 := by
  decide +kernel
/-- Cell 28 at j = 3124: u = 409824419 + 3124*452984832 = 1415534439587, B = 815347837202194, arrivals 362/278. -/
theorem cell28_arrivals :
    iter 362 815347837202194 = 1 ∧ iter 278 7338130534819745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815347837202194 ↔ P 7338130534819745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 361, value 2. -/
theorem cell28_meet : iter 361 815347837202194 = iter 361 7338130534819745 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3124: [5, 6, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 115164946 ≠ iter k 1036484513 ∧
    iter k 230383378 ≠ iter k 2073450401 ∧
    iter k 235870121746 ≠ iter k 2122831095713 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3124
