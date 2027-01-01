set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3237.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3237, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3237 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3237.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3237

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










/-- Cell 0 at j = 3237: u = 0 + 3237*2 = 6474, B = 3729106, arrivals 179/114. -/
theorem cell0_arrivals :
    iter 179 3729106 = 1 ∧ iter 114 33561953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3729106 ↔ P 33561953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3729106 ≠ iter k 33561953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3237: u = 1 + 3237*4 = 12949, B = 7458706, arrivals 96/77. -/
theorem cell1_arrivals :
    iter 96 7458706 = 1 ∧ iter 77 67128353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7458706 ↔ P 67128353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7458706 ≠ iter k 67128353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3237: u = 7 + 3237*8 = 25903, B = 14920210, arrivals 116/162. -/
theorem cell2_arrivals :
    iter 116 14920210 = 1 ∧ iter 162 134281889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14920210 ↔ P 134281889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 14920210 = iter 161 134281889 := by
  decide +kernel
/-- Cell 3 at j = 3237: u = 11 + 3237*16 = 51803, B = 29838610, arrivals 98/117. -/
theorem cell3_arrivals :
    iter 98 29838610 = 1 ∧ iter 117 268547489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29838610 ↔ P 268547489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29838610 ≠ iter k 268547489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3237: u = 19 + 3237*32 = 103603, B = 59675410, arrivals 99/126. -/
theorem cell4_arrivals :
    iter 99 59675410 = 1 ∧ iter 126 537078689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59675410 ↔ P 537078689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59675410 ≠ iter k 537078689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3237: u = 3 + 3237*64 = 207171, B = 119330578, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 119330578 = 1 ∧ iter 157 1073975201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119330578 ↔ P 1073975201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 5382011. -/
theorem cell5_meet : iter 33 119330578 = iter 33 1073975201 := by
  decide +kernel
/-- Cell 6 at j = 3237: u = 99 + 3237*128 = 414435, B = 238714642, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 238714642 = 1 ∧ iter 120 2148431777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238714642 ↔ P 2148431777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 30246437. -/
theorem cell6_meet : iter 22 238714642 = iter 22 2148431777 := by
  decide +kernel
/-- Cell 7 at j = 3237: u = 35 + 3237*256 = 828707, B = 477335314, arrivals 186/205. -/
theorem cell7_arrivals :
    iter 186 477335314 = 1 ∧ iter 205 4296017825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477335314 ↔ P 4296017825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 477335314 ≠ iter k 4296017825 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3237: u = 419 + 3237*512 = 1657763, B = 954871570, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 954871570 = 1 ∧ iter 133 8593844129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954871570 ↔ P 8593844129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 68055410. -/
theorem cell8_meet : iter 26 954871570 = iter 26 8593844129 := by
  decide +kernel
/-- Cell 9 at j = 3237: u = 675 + 3237*1024 = 3315363, B = 1909649170, arrivals 169/123. -/
theorem cell9_arrivals :
    iter 169 1909649170 = 1 ∧ iter 123 17186842529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1909649170 ↔ P 17186842529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1909649170 = iter 168 17186842529 := by
  decide +kernel
/-- Cell 10 at j = 3237: u = 163 + 3237*2048 = 6629539, B = 3818614546, arrivals 208/86. -/
theorem cell10_arrivals :
    iter 208 3818614546 = 1 ∧ iter 86 34367530913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3818614546 ↔ P 34367530913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3818614546 = iter 207 34367530913 := by
  decide +kernel
/-- Cell 11 at j = 3237: u = 1187 + 3237*4096 = 13259939, B = 7637724946, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7637724946 = 1 ∧ iter 163 68739524513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7637724946 ↔ P 68739524513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 20. -/
theorem cell11_meet : iter 157 7637724946 = iter 157 68739524513 := by
  decide +kernel
/-- Cell 12 at j = 3237: u = 7331 + 3237*8192 = 26524835, B = 15278305042, arrivals 126/191. -/
theorem cell12_arrivals :
    iter 126 15278305042 = 1 ∧ iter 191 137504745377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15278305042 ↔ P 137504745377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15278305042 ≠ iter k 137504745377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3237: u = 3235 + 3237*16384 = 53038243, B = 30550028050, arrivals 146/187. -/
theorem cell13_arrivals :
    iter 146 30550028050 = 1 ∧ iter 187 274950252449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30550028050 ↔ P 274950252449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30550028050 ≠ iter k 274950252449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3237: u = 11427 + 3237*32768 = 106081443, B = 61102911250, arrivals 109/188. -/
theorem cell14_arrivals :
    iter 109 61102911250 = 1 ∧ iter 188 549926201249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61102911250 ↔ P 549926201249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61102911250 ≠ iter k 549926201249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3237: u = 27811 + 3237*131072 = 424307875, B = 244401336082, arrivals 138/190. -/
theorem cell16_arrivals :
    iter 138 244401336082 = 1 ∧ iter 190 2199612024737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244401336082 ↔ P 2199612024737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 244401336082 = iter 189 2199612024737 := by
  decide +kernel
/-- Cell 17 at j = 3237: u = 224419 + 3237*262144 = 848784547, B = 488899899154, arrivals 112/191. -/
theorem cell17_arrivals :
    iter 112 488899899154 = 1 ∧ iter 191 4400099092385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488899899154 ↔ P 4400099092385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 488899899154 ≠ iter k 4400099092385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3237: u = 93347 + 3237*524288 = 1697213603, B = 977595035410, arrivals 143/192. -/
theorem cell18_arrivals :
    iter 143 977595035410 = 1 ∧ iter 192 8798355318689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977595035410 ↔ P 8798355318689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 977595035410 ≠ iter k 8798355318689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3237: u = 409824419 + 3237*452984832 = 1466721725603, B = 844831713947410, arrivals 148/351. -/
theorem cell28_arrivals :
    iter 148 844831713947410 = 1 ∧ iter 351 7603485425526689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844831713947410 ↔ P 7603485425526689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 844831713947410 ≠ iter k 7603485425526689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3237: [0, 1, 3, 4, 7, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3729106 ≠ iter k 33561953 ∧
    iter k 7458706 ≠ iter k 67128353 ∧
    iter k 29838610 ≠ iter k 268547489 ∧
    iter k 59675410 ≠ iter k 537078689 ∧
    iter k 477335314 ≠ iter k 4296017825 ∧
    iter k 15278305042 ≠ iter k 137504745377 ∧
    iter k 30550028050 ≠ iter k 274950252449 ∧
    iter k 61102911250 ≠ iter k 549926201249 ∧
    iter k 488899899154 ≠ iter k 4400099092385 ∧
    iter k 977595035410 ≠ iter k 8798355318689 ∧
    iter k 844831713947410 ≠ iter k 7603485425526689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3237
