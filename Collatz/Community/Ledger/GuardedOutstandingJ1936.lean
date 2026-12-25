set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1936.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1936, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1936 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1936.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1936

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










/-- Cell 0 at j = 1936: u = 0 + 1936*2 = 3872, B = 2230354, arrivals 126/137. -/
theorem cell0_arrivals :
    iter 126 2230354 = 1 ∧ iter 137 20073185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2230354 ↔ P 20073185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2230354 ≠ iter k 20073185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1936: u = 1 + 1936*4 = 7745, B = 4461202, arrivals 65/81. -/
theorem cell1_arrivals :
    iter 65 4461202 = 1 ∧ iter 81 40150817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4461202 ↔ P 40150817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 2. -/
theorem cell1_meet : iter 80 4461202 = iter 80 40150817 := by
  decide +kernel
/-- Cell 2 at j = 1936: u = 7 + 1936*8 = 15495, B = 8925202, arrivals 82/185. -/
theorem cell2_arrivals :
    iter 82 8925202 = 1 ∧ iter 185 80326817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8925202 ↔ P 80326817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8925202 ≠ iter k 80326817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1936: u = 11 + 1936*16 = 30987, B = 17848594, arrivals 83/67. -/
theorem cell3_arrivals :
    iter 83 17848594 = 1 ∧ iter 67 160637345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17848594 ↔ P 160637345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 2. -/
theorem cell3_meet : iter 82 17848594 = iter 82 160637345 := by
  decide +kernel
/-- Cell 4 at j = 1936: u = 19 + 1936*32 = 61971, B = 35695378, arrivals 84/111. -/
theorem cell4_arrivals :
    iter 84 35695378 = 1 ∧ iter 111 321258401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35695378 ↔ P 321258401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35695378 ≠ iter k 321258401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1936: u = 3 + 1936*64 = 123907, B = 71370514, arrivals 142/131. -/
theorem cell5_arrivals :
    iter 142 71370514 = 1 ∧ iter 131 642334625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71370514 ↔ P 642334625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71370514 ≠ iter k 642334625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1936: u = 99 + 1936*128 = 247907, B = 142794514, arrivals 189/70. -/
theorem cell6_arrivals :
    iter 189 142794514 = 1 ∧ iter 70 1285150625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142794514 ↔ P 1285150625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 142794514 ≠ iter k 1285150625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1936: u = 35 + 1936*256 = 495651, B = 285495058, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 285495058 = 1 ∧ iter 133 2569455521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285495058 ↔ P 2569455521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28581743. -/
theorem cell7_meet : iter 16 285495058 = iter 16 2569455521 := by
  decide +kernel
/-- Cell 8 at j = 1936: u = 419 + 1936*512 = 991651, B = 571191058, arrivals 191/191. -/
theorem cell8_arrivals :
    iter 191 571191058 = 1 ∧ iter 191 5140719521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571191058 ↔ P 5140719521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 42887702. -/
theorem cell8_meet : iter 18 571191058 = iter 18 5140719521 := by
  decide +kernel
/-- Cell 9 at j = 1936: u = 675 + 1936*1024 = 1983139, B = 1142288146, arrivals 89/135. -/
theorem cell9_arrivals :
    iter 89 1142288146 = 1 ∧ iter 135 10280593313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142288146 ↔ P 10280593313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 2. -/
theorem cell9_meet : iter 134 1142288146 = iter 134 10280593313 := by
  decide +kernel
/-- Cell 10 at j = 1936: u = 163 + 1936*2048 = 3965091, B = 2283892498, arrivals 155/185. -/
theorem cell10_arrivals :
    iter 155 2283892498 = 1 ∧ iter 185 20555032481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2283892498 ↔ P 20555032481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 2283892498 = iter 184 20555032481 := by
  decide +kernel
/-- Cell 11 at j = 1936: u = 1187 + 1936*4096 = 7931043, B = 4568280850, arrivals 140/137. -/
theorem cell11_arrivals :
    iter 140 4568280850 = 1 ∧ iter 137 41114527649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4568280850 ↔ P 41114527649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4568280850 ≠ iter k 41114527649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1936: u = 7331 + 1936*8192 = 15867043, B = 9139416850, arrivals 138/195. -/
theorem cell12_arrivals :
    iter 138 9139416850 = 1 ∧ iter 195 82254751649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9139416850 ↔ P 82254751649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9139416850 ≠ iter k 82254751649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1936: u = 3235 + 1936*16384 = 31722659, B = 18272251666, arrivals 123/207. -/
theorem cell13_arrivals :
    iter 123 18272251666 = 1 ∧ iter 207 164450264993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18272251666 ↔ P 164450264993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 18272251666 = iter 206 164450264993 := by
  decide +kernel
/-- Cell 14 at j = 1936: u = 11427 + 1936*32768 = 63450275, B = 36547358482, arrivals 178/124. -/
theorem cell14_arrivals :
    iter 178 36547358482 = 1 ∧ iter 124 328926226337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36547358482 ↔ P 328926226337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 36547358482 = iter 177 328926226337 := by
  decide +kernel
/-- Cell 16 at j = 1936: u = 27811 + 1936*131072 = 253783203, B = 146179125010, arrivals 123/199. -/
theorem cell16_arrivals :
    iter 123 146179125010 = 1 ∧ iter 199 1315612125089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146179125010 ↔ P 1315612125089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 146179125010 = iter 198 1315612125089 := by
  decide +kernel
/-- Cell 17 at j = 1936: u = 224419 + 1936*262144 = 507735203, B = 292455477010, arrivals 143/181. -/
theorem cell17_arrivals :
    iter 143 292455477010 = 1 ∧ iter 181 2632099293089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292455477010 ↔ P 2632099293089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 292455477010 = iter 180 2632099293089 := by
  decide +kernel
/-- Cell 18 at j = 1936: u = 93347 + 1936*524288 = 1015114915, B = 584706191122, arrivals 125/155. -/
theorem cell18_arrivals :
    iter 125 584706191122 = 1 ∧ iter 155 5262355720097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584706191122 ↔ P 5262355720097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2. -/
theorem cell18_meet : iter 154 584706191122 = iter 154 5262355720097 := by
  decide +kernel
/-- Cell 28 at j = 1936: u = 409824419 + 1936*452984832 = 877388459171, B = 505375752482578, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 505375752482578 = 1 ∧ iter 187 4548381772343201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505375752482578 ↔ P 4548381772343201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 149, value 47864. -/
theorem cell28_meet : iter 149 505375752482578 = iter 149 4548381772343201 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1936: [0, 2, 4, 5, 6, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2230354 ≠ iter k 20073185 ∧
    iter k 8925202 ≠ iter k 80326817 ∧
    iter k 35695378 ≠ iter k 321258401 ∧
    iter k 71370514 ≠ iter k 642334625 ∧
    iter k 142794514 ≠ iter k 1285150625 ∧
    iter k 4568280850 ≠ iter k 41114527649 ∧
    iter k 9139416850 ≠ iter k 82254751649 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1936
