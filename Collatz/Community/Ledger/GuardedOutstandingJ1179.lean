set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1179.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1179, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1179 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1179.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1179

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










/-- Cell 0 at j = 1179: u = 0 + 1179*2 = 2358, B = 1358290, arrivals 92/95. -/
theorem cell0_arrivals :
    iter 92 1358290 = 1 ∧ iter 95 12224609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1358290 ↔ P 12224609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1358290 ≠ iter k 12224609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1179: u = 1 + 1179*4 = 4717, B = 2717074, arrivals 74/150. -/
theorem cell1_arrivals :
    iter 74 2717074 = 1 ∧ iter 150 24453665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2717074 ↔ P 24453665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 2717074 = iter 149 24453665 := by
  decide +kernel
/-- Cell 2 at j = 1179: u = 7 + 1179*8 = 9439, B = 5436946, arrivals 105/151. -/
theorem cell2_arrivals :
    iter 105 5436946 = 1 ∧ iter 151 48932513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5436946 ↔ P 48932513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 5436946 = iter 150 48932513 := by
  decide +kernel
/-- Cell 3 at j = 1179: u = 11 + 1179*16 = 18875, B = 10872082, arrivals 133/98. -/
theorem cell3_arrivals :
    iter 133 10872082 = 1 ∧ iter 98 97848737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10872082 ↔ P 97848737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10872082 ≠ iter k 97848737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1179: u = 19 + 1179*32 = 37747, B = 21742354, arrivals 80/172. -/
theorem cell4_arrivals :
    iter 80 21742354 = 1 ∧ iter 172 195681185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21742354 ↔ P 195681185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 21742354 = iter 171 195681185 := by
  decide +kernel
/-- Cell 5 at j = 1179: u = 3 + 1179*64 = 75459, B = 43464466, arrivals 135/154. -/
theorem cell5_arrivals :
    iter 135 43464466 = 1 ∧ iter 154 391180193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43464466 ↔ P 391180193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 43464466 ≠ iter k 391180193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1179: u = 99 + 1179*128 = 151011, B = 86982418, arrivals 139/101. -/
theorem cell6_arrivals :
    iter 139 86982418 = 1 ∧ iter 101 782841761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86982418 ↔ P 782841761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 86982418 = iter 138 782841761 := by
  decide +kernel
/-- Cell 7 at j = 1179: u = 35 + 1179*256 = 301859, B = 173870866, arrivals 221/137. -/
theorem cell7_arrivals :
    iter 221 173870866 = 1 ∧ iter 137 1564837793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173870866 ↔ P 1564837793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 220, value 2. -/
theorem cell7_meet : iter 220 173870866 = iter 220 1564837793 := by
  decide +kernel
/-- Cell 8 at j = 1179: u = 419 + 1179*512 = 604067, B = 347942674, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 347942674 = 1 ∧ iter 157 3131484065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347942674 ↔ P 3131484065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 930995. -/
theorem cell8_meet : iter 45 347942674 = iter 45 3131484065 := by
  decide +kernel
/-- Cell 9 at j = 1179: u = 675 + 1179*1024 = 1207971, B = 695791378, arrivals 139/104. -/
theorem cell9_arrivals :
    iter 139 695791378 = 1 ∧ iter 104 6262122401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695791378 ↔ P 6262122401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 695791378 ≠ iter k 6262122401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1179: u = 163 + 1179*2048 = 2414755, B = 1390898962, arrivals 151/216. -/
theorem cell10_arrivals :
    iter 151 1390898962 = 1 ∧ iter 216 12518090657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1390898962 ↔ P 12518090657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1390898962 ≠ iter k 12518090657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1179: u = 1187 + 1179*4096 = 4830371, B = 2782293778, arrivals 95/103. -/
theorem cell11_arrivals :
    iter 95 2782293778 = 1 ∧ iter 103 25040644001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2782293778 ↔ P 25040644001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 102, value 2. -/
theorem cell11_meet : iter 102 2782293778 = iter 102 25040644001 := by
  decide +kernel
/-- Cell 12 at j = 1179: u = 7331 + 1179*8192 = 9665699, B = 5567442706, arrivals 245/142. -/
theorem cell12_arrivals :
    iter 245 5567442706 = 1 ∧ iter 142 50106984353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5567442706 ↔ P 50106984353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5567442706 ≠ iter k 50106984353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1179: u = 3235 + 1179*16384 = 19319971, B = 11128303378, arrivals 208/154. -/
theorem cell13_arrivals :
    iter 208 11128303378 = 1 ∧ iter 154 100154730401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11128303378 ↔ P 100154730401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 11128303378 = iter 207 100154730401 := by
  decide +kernel
/-- Cell 14 at j = 1179: u = 11427 + 1179*32768 = 38644899, B = 22259461906, arrivals 144/209. -/
theorem cell14_arrivals :
    iter 144 22259461906 = 1 ∧ iter 209 200335157153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22259461906 ↔ P 200335157153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22259461906 ≠ iter k 200335157153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1179: u = 27811 + 1179*131072 = 154561699, B = 89027538706, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 89027538706 = 1 ∧ iter 111 801247848353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89027538706 ↔ P 801247848353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 176254229. -/
theorem cell16_meet : iter 28 89027538706 = iter 28 801247848353 := by
  decide +kernel
/-- Cell 17 at j = 1179: u = 224419 + 1179*262144 = 309292195, B = 178152304402, arrivals 112/174. -/
theorem cell17_arrivals :
    iter 112 178152304402 = 1 ∧ iter 174 1603370739617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178152304402 ↔ P 1603370739617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 178152304402 = iter 173 1603370739617 := by
  decide +kernel
/-- Cell 18 at j = 1179: u = 93347 + 1179*524288 = 618228899, B = 356099845906, arrivals 113/151. -/
theorem cell18_arrivals :
    iter 113 356099845906 = 1 ∧ iter 151 3204898613153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356099845906 ↔ P 3204898613153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 356099845906 = iter 150 3204898613153 := by
  decide +kernel
/-- Cell 28 at j = 1179: u = 409824419 + 1179*452984832 = 534478941347, B = 307859870215954, arrivals 229/256. -/
theorem cell28_arrivals :
    iter 229 307859870215954 = 1 ∧ iter 256 2770738831943585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307859870215954 ↔ P 2770738831943585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 307859870215954 ≠ iter k 2770738831943585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1179: [0, 3, 5, 9, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1358290 ≠ iter k 12224609 ∧
    iter k 10872082 ≠ iter k 97848737 ∧
    iter k 43464466 ≠ iter k 391180193 ∧
    iter k 695791378 ≠ iter k 6262122401 ∧
    iter k 1390898962 ≠ iter k 12518090657 ∧
    iter k 5567442706 ≠ iter k 50106984353 ∧
    iter k 22259461906 ≠ iter k 200335157153 ∧
    iter k 307859870215954 ≠ iter k 2770738831943585 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1179
