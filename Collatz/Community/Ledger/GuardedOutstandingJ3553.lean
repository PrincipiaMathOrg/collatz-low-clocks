set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3553.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3553, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3553 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3553.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3553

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










/-- Cell 0 at j = 3553: u = 0 + 3553*2 = 7106, B = 4093138, arrivals 76/168. -/
theorem cell0_arrivals :
    iter 76 4093138 = 1 ∧ iter 168 36838241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4093138 ↔ P 36838241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4093138 = iter 167 36838241 := by
  decide +kernel
/-- Cell 1 at j = 3553: u = 1 + 3553*4 = 14213, B = 8186770, arrivals 74/196. -/
theorem cell1_arrivals :
    iter 74 8186770 = 1 ∧ iter 196 73680929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8186770 ↔ P 73680929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 195, value 2. -/
theorem cell1_meet : iter 195 8186770 = iter 195 73680929 := by
  decide +kernel
/-- Cell 2 at j = 3553: u = 7 + 3553*8 = 28431, B = 16376338, arrivals 132/113. -/
theorem cell2_arrivals :
    iter 132 16376338 = 1 ∧ iter 113 147387041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16376338 ↔ P 147387041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16376338 ≠ iter k 147387041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3553: u = 11 + 3553*16 = 56859, B = 32750866, arrivals 190/190. -/
theorem cell3_arrivals :
    iter 190 32750866 = 1 ∧ iter 190 294757793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32750866 ↔ P 294757793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2855. -/
theorem cell3_meet : iter 107 32750866 = iter 107 294757793 := by
  decide +kernel
/-- Cell 4 at j = 3553: u = 19 + 3553*32 = 113715, B = 65499922, arrivals 115/77. -/
theorem cell4_arrivals :
    iter 115 65499922 = 1 ∧ iter 77 589499297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65499922 ↔ P 589499297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 65499922 = iter 114 589499297 := by
  decide +kernel
/-- Cell 5 at j = 3553: u = 3 + 3553*64 = 227395, B = 130979602, arrivals 116/130. -/
theorem cell5_arrivals :
    iter 116 130979602 = 1 ∧ iter 130 1178816417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130979602 ↔ P 1178816417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 130979602 = iter 129 1178816417 := by
  decide +kernel
/-- Cell 6 at j = 3553: u = 99 + 3553*128 = 454883, B = 262012690, arrivals 117/131. -/
theorem cell6_arrivals :
    iter 117 262012690 = 1 ∧ iter 131 2358114209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262012690 ↔ P 2358114209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 262012690 = iter 130 2358114209 := by
  decide +kernel
/-- Cell 7 at j = 3553: u = 35 + 3553*256 = 909603, B = 523931410, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 523931410 = 1 ∧ iter 118 4715382689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523931410 ↔ P 4715382689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 78678452. -/
theorem cell7_meet : iter 17 523931410 = iter 17 4715382689 := by
  decide +kernel
/-- Cell 8 at j = 3553: u = 419 + 3553*512 = 1819555, B = 1048063762, arrivals 203/195. -/
theorem cell8_arrivals :
    iter 203 1048063762 = 1 ∧ iter 195 9432573857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048063762 ↔ P 9432573857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 1048063762 = iter 202 9432573857 := by
  decide +kernel
/-- Cell 9 at j = 3553: u = 675 + 3553*1024 = 3638947, B = 2096033554, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 2096033554 = 1 ∧ iter 150 18864301985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2096033554 ↔ P 18864301985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 132789395. -/
theorem cell9_meet : iter 23 2096033554 = iter 23 18864301985 := by
  decide +kernel
/-- Cell 10 at j = 3553: u = 163 + 3553*2048 = 7276707, B = 4191383314, arrivals 159/308. -/
theorem cell10_arrivals :
    iter 159 4191383314 = 1 ∧ iter 308 37722449825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4191383314 ↔ P 37722449825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4191383314 ≠ iter k 37722449825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3553: u = 1187 + 3553*4096 = 14554275, B = 8383262482, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8383262482 = 1 ∧ iter 198 75449362337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8383262482 ↔ P 75449362337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 13292552. -/
theorem cell11_meet : iter 41 8383262482 = iter 41 75449362337 := by
  decide +kernel
/-- Cell 12 at j = 3553: u = 7331 + 3553*8192 = 29113507, B = 16769380114, arrivals 180/283. -/
theorem cell12_arrivals :
    iter 180 16769380114 = 1 ∧ iter 283 150924421025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16769380114 ↔ P 150924421025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16769380114 ≠ iter k 150924421025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3553: u = 3235 + 3553*16384 = 58215587, B = 33532178194, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 33532178194 = 1 ∧ iter 124 301789603745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33532178194 ↔ P 301789603745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 947360. -/
theorem cell13_meet : iter 69 33532178194 = iter 69 301789603745 := by
  decide +kernel
/-- Cell 14 at j = 3553: u = 11427 + 3553*32768 = 116436131, B = 67067211538, arrivals 163/228. -/
theorem cell14_arrivals :
    iter 163 67067211538 = 1 ∧ iter 228 603604903841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67067211538 ↔ P 603604903841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67067211538 ≠ iter k 603604903841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3553: u = 27811 + 3553*131072 = 465726627, B = 268258537234, arrivals 165/127. -/
theorem cell16_arrivals :
    iter 165 268258537234 = 1 ∧ iter 127 2414326835105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268258537234 ↔ P 2414326835105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 268258537234 = iter 164 2414326835105 := by
  decide +kernel
/-- Cell 17 at j = 3553: u = 224419 + 3553*262144 = 931622051, B = 536614301458, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 536614301458 = 1 ∧ iter 174 4829528713121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536614301458 ↔ P 4829528713121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 4880. -/
theorem cell17_meet : iter 144 536614301458 = iter 144 4829528713121 := by
  decide +kernel
/-- Cell 18 at j = 3553: u = 93347 + 3553*524288 = 1862888611, B = 1073023840018, arrivals 243/129. -/
theorem cell18_arrivals :
    iter 243 1073023840018 = 1 ∧ iter 129 9657214560161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073023840018 ↔ P 9657214560161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 1073023840018 = iter 242 9657214560161 := by
  decide +kernel
/-- Cell 28 at j = 3553: u = 409824419 + 3553*452984832 = 1609864932515, B = 927282201128722, arrivals 180/191. -/
theorem cell28_arrivals :
    iter 180 927282201128722 = 1 ∧ iter 191 8345539810158497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927282201128722 ↔ P 8345539810158497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 927282201128722 ≠ iter k 8345539810158497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3553: [2, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16376338 ≠ iter k 147387041 ∧
    iter k 4191383314 ≠ iter k 37722449825 ∧
    iter k 16769380114 ≠ iter k 150924421025 ∧
    iter k 67067211538 ≠ iter k 603604903841 ∧
    iter k 927282201128722 ≠ iter k 8345539810158497 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3553
