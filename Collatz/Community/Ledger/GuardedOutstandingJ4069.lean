set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4069.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4069, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4069 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4069.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4069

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










/-- Cell 0 at j = 4069: u = 0 + 4069*2 = 8138, B = 4687570, arrivals 192/100. -/
theorem cell0_arrivals :
    iter 192 4687570 = 1 ∧ iter 100 42188129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4687570 ↔ P 42188129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4687570 = iter 191 42188129 := by
  decide +kernel
/-- Cell 1 at j = 4069: u = 1 + 4069*4 = 16277, B = 9375634, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 9375634 = 1 ∧ iter 120 84380705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9375634 ↔ P 84380705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 911. -/
theorem cell1_meet : iter 91 9375634 = iter 91 84380705 := by
  decide +kernel
/-- Cell 2 at j = 4069: u = 7 + 4069*8 = 32559, B = 18754066, arrivals 105/91. -/
theorem cell2_arrivals :
    iter 105 18754066 = 1 ∧ iter 91 168786593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18754066 ↔ P 168786593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 18754066 = iter 104 168786593 := by
  decide +kernel
/-- Cell 3 at j = 4069: u = 11 + 4069*16 = 65115, B = 37506322, arrivals 92/149. -/
theorem cell3_arrivals :
    iter 92 37506322 = 1 ∧ iter 149 337556897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37506322 ↔ P 337556897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37506322 ≠ iter k 337556897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4069: u = 19 + 4069*32 = 130227, B = 75010834, arrivals 93/107. -/
theorem cell4_arrivals :
    iter 93 75010834 = 1 ∧ iter 107 675097505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75010834 ↔ P 675097505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 75010834 = iter 106 675097505 := by
  decide +kernel
/-- Cell 5 at j = 4069: u = 3 + 4069*64 = 260419, B = 150001426, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 150001426 = 1 ∧ iter 124 1350012833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150001426 ↔ P 1350012833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 9020423. -/
theorem cell5_meet : iter 31 150001426 = iter 31 1350012833 := by
  decide +kernel
/-- Cell 6 at j = 4069: u = 99 + 4069*128 = 520931, B = 300056338, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 300056338 = 1 ∧ iter 152 2700507041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300056338 ↔ P 2700507041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 11909. -/
theorem cell6_meet : iter 59 300056338 = iter 59 2700507041 := by
  decide +kernel
/-- Cell 7 at j = 4069: u = 35 + 4069*256 = 1041699, B = 600018706, arrivals 180/126. -/
theorem cell7_arrivals :
    iter 180 600018706 = 1 ∧ iter 126 5400168353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600018706 ↔ P 5400168353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 600018706 = iter 179 5400168353 := by
  decide +kernel
/-- Cell 8 at j = 4069: u = 419 + 4069*512 = 2083747, B = 1200238354, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1200238354 = 1 ∧ iter 154 10802145185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200238354 ↔ P 10802145185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 64, value 4466. -/
theorem cell8_meet : iter 64 1200238354 = iter 64 10802145185 := by
  decide +kernel
/-- Cell 9 at j = 4069: u = 675 + 4069*1024 = 4167331, B = 2400382738, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 2400382738 = 1 ∧ iter 112 21603444641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2400382738 ↔ P 21603444641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 38017685. -/
theorem cell9_meet : iter 25 2400382738 = iter 25 21603444641 := by
  decide +kernel
/-- Cell 10 at j = 4069: u = 163 + 4069*2048 = 8333475, B = 4800081682, arrivals 202/202. -/
theorem cell10_arrivals :
    iter 202 4800081682 = 1 ∧ iter 202 43200735137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4800081682 ↔ P 43200735137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 235136. -/
theorem cell10_meet : iter 111 4800081682 = iter 111 43200735137 := by
  decide +kernel
/-- Cell 11 at j = 4069: u = 1187 + 4069*4096 = 16667811, B = 9600659218, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9600659218 = 1 ∧ iter 130 86405932961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9600659218 ↔ P 86405932961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 85532024. -/
theorem cell11_meet : iter 29 9600659218 = iter 29 86405932961 := by
  decide +kernel
/-- Cell 12 at j = 4069: u = 7331 + 4069*8192 = 33340579, B = 19204173586, arrivals 131/288. -/
theorem cell12_arrivals :
    iter 131 19204173586 = 1 ∧ iter 288 172837562273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19204173586 ↔ P 172837562273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19204173586 ≠ iter k 172837562273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4069: u = 3235 + 4069*16384 = 66669731, B = 38401765138, arrivals 205/102. -/
theorem cell13_arrivals :
    iter 205 38401765138 = 1 ∧ iter 102 345615886241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38401765138 ↔ P 345615886241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38401765138 ≠ iter k 345615886241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4069: u = 11427 + 4069*32768 = 133344419, B = 76806385426, arrivals 214/214. -/
theorem cell14_arrivals :
    iter 214 76806385426 = 1 ∧ iter 214 691257468833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76806385426 ↔ P 691257468833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 16702895. -/
theorem cell14_meet : iter 93 76806385426 = iter 93 691257468833 := by
  decide +kernel
/-- Cell 16 at j = 4069: u = 27811 + 4069*131072 = 533359779, B = 307215232786, arrivals 216/246. -/
theorem cell16_arrivals :
    iter 216 307215232786 = 1 ∧ iter 246 2764937095073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307215232786 ↔ P 2764937095073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 307215232786 = iter 245 2764937095073 := by
  decide +kernel
/-- Cell 17 at j = 4069: u = 224419 + 4069*262144 = 1066888355, B = 614527692562, arrivals 106/155. -/
theorem cell17_arrivals :
    iter 106 614527692562 = 1 ∧ iter 155 5530749233057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614527692562 ↔ P 5530749233057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 614527692562 ≠ iter k 5530749233057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4069: u = 93347 + 4069*524288 = 2133421219, B = 1228850622226, arrivals 210/153. -/
theorem cell18_arrivals :
    iter 210 1228850622226 = 1 ∧ iter 153 11059655600033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228850622226 ↔ P 11059655600033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1228850622226 ≠ iter k 11059655600033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4069: u = 409824419 + 4069*452984832 = 1843605105827, B = 1061916540956434, arrivals 253/188. -/
theorem cell28_arrivals :
    iter 253 1061916540956434 = 1 ∧ iter 188 9557248868607905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061916540956434 ↔ P 9557248868607905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1061916540956434 ≠ iter k 9557248868607905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4069: [3, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37506322 ≠ iter k 337556897 ∧
    iter k 19204173586 ≠ iter k 172837562273 ∧
    iter k 38401765138 ≠ iter k 345615886241 ∧
    iter k 614527692562 ≠ iter k 5530749233057 ∧
    iter k 1228850622226 ≠ iter k 11059655600033 ∧
    iter k 1061916540956434 ≠ iter k 9557248868607905 :=
  ⟨cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4069
