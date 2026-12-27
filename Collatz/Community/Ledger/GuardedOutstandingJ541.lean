set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 541.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 541, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 541 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 541.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ541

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










/-- Cell 0 at j = 541: u = 0 + 541*2 = 1082, B = 623314, arrivals 113/75. -/
theorem cell0_arrivals :
    iter 113 623314 = 1 ∧ iter 75 5609825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623314 ↔ P 5609825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 623314 = iter 112 5609825 := by
  decide +kernel
/-- Cell 1 at j = 541: u = 1 + 541*4 = 2165, B = 1247122, arrivals 114/160. -/
theorem cell1_arrivals :
    iter 114 1247122 = 1 ∧ iter 160 11224097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247122 ↔ P 11224097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 159, value 2. -/
theorem cell1_meet : iter 159 1247122 = iter 159 11224097 := by
  decide +kernel
/-- Cell 2 at j = 541: u = 7 + 541*8 = 4335, B = 2497042, arrivals 91/180. -/
theorem cell2_arrivals :
    iter 91 2497042 = 1 ∧ iter 180 22473377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2497042 ↔ P 22473377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2497042 ≠ iter k 22473377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 541: u = 11 + 541*16 = 8667, B = 4992274, arrivals 92/124. -/
theorem cell3_arrivals :
    iter 92 4992274 = 1 ∧ iter 124 44930465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4992274 ↔ P 44930465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 4992274 = iter 123 44930465 := by
  decide +kernel
/-- Cell 4 at j = 541: u = 19 + 541*32 = 17331, B = 9982738, arrivals 144/136. -/
theorem cell4_arrivals :
    iter 144 9982738 = 1 ∧ iter 136 89844641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9982738 ↔ P 89844641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 9982738 = iter 143 89844641 := by
  decide +kernel
/-- Cell 5 at j = 541: u = 3 + 541*64 = 34627, B = 19945234, arrivals 110/164. -/
theorem cell5_arrivals :
    iter 110 19945234 = 1 ∧ iter 164 179507105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19945234 ↔ P 179507105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 19945234 = iter 163 179507105 := by
  decide +kernel
/-- Cell 6 at j = 541: u = 99 + 541*128 = 69347, B = 39943954, arrivals 184/146. -/
theorem cell6_arrivals :
    iter 184 39943954 = 1 ∧ iter 146 359495585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39943954 ↔ P 359495585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 39943954 = iter 183 359495585 := by
  decide +kernel
/-- Cell 7 at j = 541: u = 35 + 541*256 = 138531, B = 79793938, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 79793938 = 1 ∧ iter 120 718145441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79793938 ↔ P 718145441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 43, value 1172. -/
theorem cell7_meet : iter 43 79793938 = iter 43 718145441 := by
  decide +kernel
/-- Cell 8 at j = 541: u = 419 + 541*512 = 277411, B = 159788818, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 159788818 = 1 ∧ iter 186 1438099361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159788818 ↔ P 1438099361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 641324. -/
theorem cell8_meet : iter 46 159788818 = iter 46 1438099361 := by
  decide +kernel
/-- Cell 9 at j = 541: u = 675 + 541*1024 = 554659, B = 319483666, arrivals 114/168. -/
theorem cell9_arrivals :
    iter 114 319483666 = 1 ∧ iter 168 2875352993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319483666 ↔ P 2875352993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 319483666 = iter 167 2875352993 := by
  decide +kernel
/-- Cell 10 at j = 541: u = 163 + 541*2048 = 1108131, B = 638283538, arrivals 161/115. -/
theorem cell10_arrivals :
    iter 161 638283538 = 1 ∧ iter 115 5744551841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638283538 ↔ P 5744551841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 638283538 = iter 160 5744551841 := by
  decide +kernel
/-- Cell 11 at j = 541: u = 1187 + 541*4096 = 2217123, B = 1277062930, arrivals 132/162. -/
theorem cell11_arrivals :
    iter 132 1277062930 = 1 ∧ iter 162 11493566369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1277062930 ↔ P 11493566369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 1277062930 = iter 161 11493566369 := by
  decide +kernel
/-- Cell 12 at j = 541: u = 7331 + 541*8192 = 4439203, B = 2556981010, arrivals 101/190. -/
theorem cell12_arrivals :
    iter 101 2556981010 = 1 ∧ iter 190 23012829089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2556981010 ↔ P 23012829089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2556981010 ≠ iter k 23012829089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 541: u = 3235 + 541*16384 = 8866979, B = 5107379986, arrivals 134/202. -/
theorem cell13_arrivals :
    iter 134 5107379986 = 1 ∧ iter 202 45966419873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5107379986 ↔ P 45966419873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 5107379986 = iter 201 45966419873 := by
  decide +kernel
/-- Cell 14 at j = 541: u = 11427 + 541*32768 = 17738915, B = 10217615122, arrivals 119/119. -/
theorem cell14_arrivals :
    iter 119 10217615122 = 1 ∧ iter 119 91958536097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10217615122 ↔ P 91958536097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 123027194. -/
theorem cell14_meet : iter 46 10217615122 = iter 46 91958536097 := by
  decide +kernel
/-- Cell 16 at j = 541: u = 27811 + 541*131072 = 70937763, B = 40860151570, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 40860151570 = 1 ∧ iter 167 367741364129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40860151570 ↔ P 367741364129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 6073886. -/
theorem cell16_meet : iter 46 40860151570 = iter 46 367741364129 := by
  decide +kernel
/-- Cell 17 at j = 541: u = 224419 + 541*262144 = 142044323, B = 81817530130, arrivals 149/141. -/
theorem cell17_arrivals :
    iter 149 81817530130 = 1 ∧ iter 141 736357771169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81817530130 ↔ P 736357771169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 81817530130 = iter 148 736357771169 := by
  decide +kernel
/-- Cell 18 at j = 541: u = 93347 + 541*524288 = 283733155, B = 163430297362, arrivals 139/180. -/
theorem cell18_arrivals :
    iter 139 163430297362 = 1 ∧ iter 180 1470872676257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163430297362 ↔ P 1470872676257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 163430297362 ≠ iter k 1470872676257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 541: u = 409824419 + 541*452984832 = 245474618531, B = 141393380273938, arrivals 304/212. -/
theorem cell28_arrivals :
    iter 304 141393380273938 = 1 ∧ iter 212 1272540422465441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141393380273938 ↔ P 1272540422465441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 303, value 2. -/
theorem cell28_meet : iter 303 141393380273938 = iter 303 1272540422465441 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 541: [2, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2497042 ≠ iter k 22473377 ∧
    iter k 2556981010 ≠ iter k 23012829089 ∧
    iter k 163430297362 ≠ iter k 1470872676257 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ541
