set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3587.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3587, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3587 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3587.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3587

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










/-- Cell 0 at j = 3587: u = 0 + 3587*2 = 7174, B = 4132306, arrivals 130/252. -/
theorem cell0_arrivals :
    iter 130 4132306 = 1 ∧ iter 252 37190753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4132306 ↔ P 37190753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 251, value 2. -/
theorem cell0_meet : iter 251 4132306 = iter 251 37190753 := by
  decide +kernel
/-- Cell 1 at j = 3587: u = 1 + 3587*4 = 14349, B = 8265106, arrivals 131/112. -/
theorem cell1_arrivals :
    iter 131 8265106 = 1 ∧ iter 112 74385953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8265106 ↔ P 74385953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8265106 ≠ iter k 74385953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3587: u = 7 + 3587*8 = 28703, B = 16533010, arrivals 113/132. -/
theorem cell2_arrivals :
    iter 113 16533010 = 1 ∧ iter 132 148797089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16533010 ↔ P 148797089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16533010 ≠ iter k 148797089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3587: u = 11 + 3587*16 = 57403, B = 33064210, arrivals 141/133. -/
theorem cell3_arrivals :
    iter 141 33064210 = 1 ∧ iter 133 297577889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33064210 ↔ P 297577889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 33064210 = iter 140 297577889 := by
  decide +kernel
/-- Cell 4 at j = 3587: u = 19 + 3587*32 = 114803, B = 66126610, arrivals 80/134. -/
theorem cell4_arrivals :
    iter 80 66126610 = 1 ∧ iter 134 595139489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66126610 ↔ P 595139489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66126610 = iter 133 595139489 := by
  decide +kernel
/-- Cell 5 at j = 3587: u = 3 + 3587*64 = 229571, B = 132232978, arrivals 257/154. -/
theorem cell5_arrivals :
    iter 257 132232978 = 1 ∧ iter 154 1190096801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132232978 ↔ P 1190096801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132232978 ≠ iter k 1190096801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3587: u = 99 + 3587*128 = 459235, B = 264519442, arrivals 144/285. -/
theorem cell6_arrivals :
    iter 144 264519442 = 1 ∧ iter 285 2380674977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264519442 ↔ P 2380674977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 264519442 ≠ iter k 2380674977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3587: u = 35 + 3587*256 = 918307, B = 528944914, arrivals 156/83. -/
theorem cell7_arrivals :
    iter 156 528944914 = 1 ∧ iter 83 4760504225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528944914 ↔ P 4760504225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 528944914 ≠ iter k 4760504225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3587: u = 419 + 3587*512 = 1836963, B = 1058090770, arrivals 138/157. -/
theorem cell8_arrivals :
    iter 138 1058090770 = 1 ∧ iter 157 9522816929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058090770 ↔ P 9522816929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1058090770 ≠ iter k 9522816929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3587: u = 675 + 3587*1024 = 3673763, B = 2116087570, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2116087570 = 1 ∧ iter 139 19044788129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2116087570 ↔ P 19044788129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 1061633. -/
theorem cell9_meet : iter 49 2116087570 = iter 49 19044788129 := by
  decide +kernel
/-- Cell 10 at j = 3587: u = 163 + 3587*2048 = 7346339, B = 4231491346, arrivals 86/86. -/
theorem cell10_arrivals :
    iter 86 4231491346 = 1 ∧ iter 86 38083422113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4231491346 ↔ P 38083422113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 38, value 1987994. -/
theorem cell10_meet : iter 38 4231491346 = iter 38 38083422113 := by
  decide +kernel
/-- Cell 11 at j = 3587: u = 1187 + 3587*4096 = 14693539, B = 8463478546, arrivals 122/187. -/
theorem cell11_arrivals :
    iter 122 8463478546 = 1 ∧ iter 187 76171306913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8463478546 ↔ P 76171306913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8463478546 ≠ iter k 76171306913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3587: u = 7331 + 3587*8192 = 29392035, B = 16929812242, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 16929812242 = 1 ∧ iter 150 152368310177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16929812242 ↔ P 152368310177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 35, value 190890749. -/
theorem cell12_meet : iter 35 16929812242 = iter 35 152368310177 := by
  decide +kernel
/-- Cell 13 at j = 3587: u = 3235 + 3587*16384 = 58772643, B = 33853042450, arrivals 124/189. -/
theorem cell13_arrivals :
    iter 124 33853042450 = 1 ∧ iter 189 304677382049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33853042450 ↔ P 304677382049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33853042450 ≠ iter k 304677382049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3587: u = 11427 + 3587*32768 = 117550243, B = 67708940050, arrivals 144/125. -/
theorem cell14_arrivals :
    iter 144 67708940050 = 1 ∧ iter 125 609380460449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67708940050 ↔ P 609380460449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67708940050 ≠ iter k 609380460449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3587: u = 27811 + 3587*131072 = 470183075, B = 270825451282, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 270825451282 = 1 ∧ iter 127 2437429061537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270825451282 ↔ P 2437429061537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 38. -/
theorem cell16_meet : iter 112 270825451282 = iter 112 2437429061537 := by
  decide +kernel
/-- Cell 17 at j = 3587: u = 224419 + 3587*262144 = 940534947, B = 541748129554, arrivals 155/131. -/
theorem cell17_arrivals :
    iter 155 541748129554 = 1 ∧ iter 131 4875733165985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541748129554 ↔ P 4875733165985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 541748129554 = iter 154 4875733165985 := by
  decide +kernel
/-- Cell 18 at j = 3587: u = 93347 + 3587*524288 = 1880714403, B = 1083291496210, arrivals 194/205. -/
theorem cell18_arrivals :
    iter 194 1083291496210 = 1 ∧ iter 205 9749623465889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083291496210 ↔ P 9749623465889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1083291496210 ≠ iter k 9749623465889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3587: u = 409824419 + 3587*452984832 = 1625266416803, B = 936153456078610, arrivals 161/229. -/
theorem cell28_arrivals :
    iter 161 936153456078610 = 1 ∧ iter 229 8425381104707489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936153456078610 ↔ P 8425381104707489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 936153456078610 = iter 228 8425381104707489 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3587: [1, 2, 5, 6, 7, 8, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8265106 ≠ iter k 74385953 ∧
    iter k 16533010 ≠ iter k 148797089 ∧
    iter k 132232978 ≠ iter k 1190096801 ∧
    iter k 264519442 ≠ iter k 2380674977 ∧
    iter k 528944914 ≠ iter k 4760504225 ∧
    iter k 1058090770 ≠ iter k 9522816929 ∧
    iter k 8463478546 ≠ iter k 76171306913 ∧
    iter k 33853042450 ≠ iter k 304677382049 ∧
    iter k 67708940050 ≠ iter k 609380460449 ∧
    iter k 1083291496210 ≠ iter k 9749623465889 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3587
