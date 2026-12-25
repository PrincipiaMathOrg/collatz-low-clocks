set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2226.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2226, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2226 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2226.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2226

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










/-- Cell 0 at j = 2226: u = 0 + 2226*2 = 4452, B = 2564434, arrivals 85/123. -/
theorem cell0_arrivals :
    iter 85 2564434 = 1 ∧ iter 123 23079905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2564434 ↔ P 23079905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2564434 = iter 122 23079905 := by
  decide +kernel
/-- Cell 1 at j = 2226: u = 1 + 2226*4 = 8905, B = 5129362, arrivals 86/124. -/
theorem cell1_arrivals :
    iter 86 5129362 = 1 ∧ iter 124 46164257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5129362 ↔ P 46164257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5129362 = iter 123 46164257 := by
  decide +kernel
/-- Cell 2 at j = 2226: u = 7 + 2226*8 = 17815, B = 10261522, arrivals 90/247. -/
theorem cell2_arrivals :
    iter 90 10261522 = 1 ∧ iter 247 92353697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10261522 ↔ P 92353697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10261522 ≠ iter k 92353697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2226: u = 11 + 2226*16 = 35627, B = 20521234, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 20521234 = 1 ∧ iter 126 184691105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20521234 ↔ P 184691105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 11. -/
theorem cell3_meet : iter 116 20521234 = iter 116 184691105 := by
  decide +kernel
/-- Cell 4 at j = 2226: u = 19 + 2226*32 = 71251, B = 41040658, arrivals 165/184. -/
theorem cell4_arrivals :
    iter 165 41040658 = 1 ∧ iter 184 369365921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41040658 ↔ P 369365921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41040658 ≠ iter k 369365921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2226: u = 3 + 2226*64 = 142467, B = 82061074, arrivals 109/147. -/
theorem cell5_arrivals :
    iter 109 82061074 = 1 ∧ iter 147 738549665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82061074 ↔ P 738549665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 82061074 = iter 146 738549665 := by
  decide +kernel
/-- Cell 6 at j = 2226: u = 99 + 2226*128 = 285027, B = 164175634, arrivals 91/143. -/
theorem cell6_arrivals :
    iter 91 164175634 = 1 ∧ iter 143 1477580705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164175634 ↔ P 1477580705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 164175634 = iter 142 1477580705 := by
  decide +kernel
/-- Cell 7 at j = 2226: u = 35 + 2226*256 = 569891, B = 328257298, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 328257298 = 1 ∧ iter 130 2954315681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328257298 ↔ P 2954315681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 2599499. -/
theorem cell7_meet : iter 26 328257298 = iter 26 2954315681 := by
  decide +kernel
/-- Cell 8 at j = 2226: u = 419 + 2226*512 = 1140131, B = 656715538, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 656715538 = 1 ∧ iter 123 5910439841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656715538 ↔ P 5910439841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 110945882. -/
theorem cell8_meet : iter 20 656715538 = iter 20 5910439841 := by
  decide +kernel
/-- Cell 9 at j = 2226: u = 675 + 2226*1024 = 2280099, B = 1313337106, arrivals 132/113. -/
theorem cell9_arrivals :
    iter 132 1313337106 = 1 ∧ iter 113 11820033953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1313337106 ↔ P 11820033953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1313337106 ≠ iter k 11820033953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2226: u = 163 + 2226*2048 = 4559011, B = 2625990418, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 2625990418 = 1 ∧ iter 133 23633913761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2625990418 ↔ P 23633913761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 693965. -/
theorem cell10_meet : iter 42 2625990418 = iter 42 23633913761 := by
  decide +kernel
/-- Cell 11 at j = 2226: u = 1187 + 2226*4096 = 9118883, B = 5252476690, arrivals 134/283. -/
theorem cell11_arrivals :
    iter 134 5252476690 = 1 ∧ iter 283 47272290209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5252476690 ↔ P 47272290209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5252476690 ≠ iter k 47272290209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2226: u = 7331 + 2226*8192 = 18242723, B = 10507808530, arrivals 81/149. -/
theorem cell12_arrivals :
    iter 81 10507808530 = 1 ∧ iter 149 94570276769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10507808530 ↔ P 94570276769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 10507808530 = iter 148 94570276769 := by
  decide +kernel
/-- Cell 13 at j = 2226: u = 3235 + 2226*16384 = 36474019, B = 21009035026, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 21009035026 = 1 ∧ iter 182 189081315233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21009035026 ↔ P 189081315233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 1721. -/
theorem cell13_meet : iter 144 21009035026 = iter 144 189081315233 := by
  decide +kernel
/-- Cell 14 at j = 2226: u = 11427 + 2226*32768 = 72952995, B = 42020925202, arrivals 175/137. -/
theorem cell14_arrivals :
    iter 175 42020925202 = 1 ∧ iter 137 378188326817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42020925202 ↔ P 378188326817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 42020925202 = iter 174 378188326817 := by
  decide +kernel
/-- Cell 16 at j = 2226: u = 27811 + 2226*131072 = 291794083, B = 168073391890, arrivals 177/139. -/
theorem cell16_arrivals :
    iter 177 168073391890 = 1 ∧ iter 139 1512660527009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168073391890 ↔ P 1512660527009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 176, value 2. -/
theorem cell16_meet : iter 176 168073391890 = iter 176 1512660527009 := by
  decide +kernel
/-- Cell 17 at j = 2226: u = 224419 + 2226*262144 = 583756963, B = 336244010770, arrivals 121/154. -/
theorem cell17_arrivals :
    iter 121 336244010770 = 1 ∧ iter 154 3026196096929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336244010770 ↔ P 3026196096929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 336244010770 ≠ iter k 3026196096929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2226: u = 93347 + 2226*524288 = 1167158435, B = 672283258642, arrivals 103/179. -/
theorem cell18_arrivals :
    iter 103 672283258642 = 1 ∧ iter 179 6050549327777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672283258642 ↔ P 6050549327777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 178, value 2. -/
theorem cell18_meet : iter 178 672283258642 = iter 178 6050549327777 := by
  decide +kernel
/-- Cell 28 at j = 2226: u = 409824419 + 2226*452984832 = 1008754060451, B = 581042338819858, arrivals 160/268. -/
theorem cell28_arrivals :
    iter 160 581042338819858 = 1 ∧ iter 268 5229381049378721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581042338819858 ↔ P 5229381049378721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 581042338819858 = iter 267 5229381049378721 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2226: [2, 4, 9, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10261522 ≠ iter k 92353697 ∧
    iter k 41040658 ≠ iter k 369365921 ∧
    iter k 1313337106 ≠ iter k 11820033953 ∧
    iter k 5252476690 ≠ iter k 47272290209 ∧
    iter k 336244010770 ≠ iter k 3026196096929 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2226
