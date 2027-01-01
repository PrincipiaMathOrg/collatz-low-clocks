set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 856.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 856, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 856 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 856.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ856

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










/-- Cell 0 at j = 856: u = 0 + 856*2 = 1712, B = 986194, arrivals 112/120. -/
theorem cell0_arrivals :
    iter 112 986194 = 1 ∧ iter 120 8875745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986194 ↔ P 8875745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 986194 = iter 119 8875745 := by
  decide +kernel
/-- Cell 1 at j = 856: u = 1 + 856*4 = 3425, B = 1972882, arrivals 186/48. -/
theorem cell1_arrivals :
    iter 186 1972882 = 1 ∧ iter 48 17755937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1972882 ↔ P 17755937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 1972882 = iter 185 17755937 := by
  decide +kernel
/-- Cell 2 at j = 856: u = 7 + 856*8 = 6855, B = 3948562, arrivals 95/122. -/
theorem cell2_arrivals :
    iter 95 3948562 = 1 ∧ iter 122 35537057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3948562 ↔ P 35537057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3948562 ≠ iter k 35537057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 856: u = 11 + 856*16 = 13707, B = 7895314, arrivals 142/115. -/
theorem cell3_arrivals :
    iter 142 7895314 = 1 ∧ iter 115 71057825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7895314 ↔ P 71057825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7895314 ≠ iter k 71057825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 856: u = 19 + 856*32 = 27411, B = 15788818, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 15788818 = 1 ∧ iter 86 142099361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15788818 ↔ P 142099361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 44507. -/
theorem cell4_meet : iter 37 15788818 = iter 37 142099361 := by
  decide +kernel
/-- Cell 5 at j = 856: u = 3 + 856*64 = 54787, B = 31557394, arrivals 190/133. -/
theorem cell5_arrivals :
    iter 190 31557394 = 1 ∧ iter 133 284016545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31557394 ↔ P 284016545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31557394 ≠ iter k 284016545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 856: u = 99 + 856*128 = 109667, B = 63168274, arrivals 88/118. -/
theorem cell6_arrivals :
    iter 88 63168274 = 1 ∧ iter 118 568514465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63168274 ↔ P 568514465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 63168274 = iter 117 568514465 := by
  decide +kernel
/-- Cell 7 at j = 856: u = 35 + 856*256 = 219171, B = 126242578, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 126242578 = 1 ∧ iter 127 1136183201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126242578 ↔ P 1136183201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12638513. -/
theorem cell7_meet : iter 16 126242578 = iter 16 1136183201 := by
  decide +kernel
/-- Cell 8 at j = 856: u = 419 + 856*512 = 438691, B = 252686098, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 252686098 = 1 ∧ iter 120 2274174881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252686098 ↔ P 2274174881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 18972857. -/
theorem cell8_meet : iter 18 252686098 = iter 18 2274174881 := by
  decide +kernel
/-- Cell 9 at j = 856: u = 675 + 856*1024 = 877219, B = 505278226, arrivals 121/140. -/
theorem cell9_arrivals :
    iter 121 505278226 = 1 ∧ iter 140 4547504033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505278226 ↔ P 4547504033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 505278226 ≠ iter k 4547504033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 856: u = 163 + 856*2048 = 1753251, B = 1009872658, arrivals 130/149. -/
theorem cell10_arrivals :
    iter 130 1009872658 = 1 ∧ iter 149 9088853921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009872658 ↔ P 9088853921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1009872658 ≠ iter k 9088853921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 856: u = 1187 + 856*4096 = 3507363, B = 2020241170, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 2020241170 = 1 ∧ iter 177 18182170529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2020241170 ↔ P 18182170529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 12988046. -/
theorem cell11_meet : iter 58 2020241170 = iter 58 18182170529 := by
  decide +kernel
/-- Cell 12 at j = 856: u = 7331 + 856*8192 = 7019683, B = 4043337490, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 4043337490 = 1 ∧ iter 132 36390037409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4043337490 ↔ P 36390037409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 9650. -/
theorem cell12_meet : iter 90 4043337490 = iter 90 36390037409 := by
  decide +kernel
/-- Cell 13 at j = 856: u = 3235 + 856*16384 = 14027939, B = 8080092946, arrivals 179/179. -/
theorem cell13_arrivals :
    iter 179 8080092946 = 1 ∧ iter 179 72720836513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8080092946 ↔ P 72720836513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 64859960. -/
theorem cell13_meet : iter 45 8080092946 = iter 45 72720836513 := by
  decide +kernel
/-- Cell 14 at j = 856: u = 11427 + 856*32768 = 28060835, B = 16163041042, arrivals 126/180. -/
theorem cell14_arrivals :
    iter 126 16163041042 = 1 ∧ iter 180 145467369377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16163041042 ↔ P 145467369377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 16163041042 = iter 179 145467369377 := by
  decide +kernel
/-- Cell 16 at j = 856: u = 27811 + 856*131072 = 112225443, B = 64641855250, arrivals 201/112. -/
theorem cell16_arrivals :
    iter 201 64641855250 = 1 ∧ iter 112 581776697249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64641855250 ↔ P 581776697249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 64641855250 ≠ iter k 581776697249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 856: u = 224419 + 856*262144 = 224619683, B = 129380937490, arrivals 102/294. -/
theorem cell17_arrivals :
    iter 102 129380937490 = 1 ∧ iter 294 1164428437409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129380937490 ↔ P 1164428437409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 293, value 2. -/
theorem cell17_meet : iter 293 129380937490 = iter 293 1164428437409 := by
  decide +kernel
/-- Cell 18 at j = 856: u = 93347 + 856*524288 = 448883875, B = 258557112082, arrivals 203/203. -/
theorem cell18_arrivals :
    iter 203 258557112082 = 1 ∧ iter 203 2327014008737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258557112082 ↔ P 2327014008737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 15184064. -/
theorem cell18_meet : iter 41 258557112082 = iter 41 2327014008737 := by
  decide +kernel
/-- Cell 28 at j = 856: u = 409824419 + 856*452984832 = 388164840611, B = 223582948192018, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 223582948192018 = 1 ∧ iter 219 2012246533728161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223582948192018 ↔ P 2012246533728161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 52520660345. -/
theorem cell28_meet : iter 39 223582948192018 = iter 39 2012246533728161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 856: [2, 3, 5, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3948562 ≠ iter k 35537057 ∧
    iter k 7895314 ≠ iter k 71057825 ∧
    iter k 31557394 ≠ iter k 284016545 ∧
    iter k 505278226 ≠ iter k 4547504033 ∧
    iter k 1009872658 ≠ iter k 9088853921 ∧
    iter k 64641855250 ≠ iter k 581776697249 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ856
