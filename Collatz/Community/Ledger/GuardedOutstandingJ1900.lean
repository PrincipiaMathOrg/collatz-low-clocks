set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1900.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1900, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1900 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1900.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1900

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










/-- Cell 0 at j = 1900: u = 0 + 1900*2 = 3800, B = 2188882, arrivals 91/129. -/
theorem cell0_arrivals :
    iter 91 2188882 = 1 ∧ iter 129 19699937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2188882 ↔ P 19699937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 2188882 = iter 128 19699937 := by
  decide +kernel
/-- Cell 1 at j = 1900: u = 1 + 1900*4 = 7601, B = 4378258, arrivals 111/203. -/
theorem cell1_arrivals :
    iter 111 4378258 = 1 ∧ iter 203 39404321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4378258 ↔ P 39404321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 202, value 2. -/
theorem cell1_meet : iter 202 4378258 = iter 202 39404321 := by
  decide +kernel
/-- Cell 2 at j = 1900: u = 7 + 1900*8 = 15207, B = 8759314, arrivals 120/204. -/
theorem cell2_arrivals :
    iter 120 8759314 = 1 ∧ iter 204 78833825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8759314 ↔ P 78833825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 8759314 = iter 203 78833825 := by
  decide +kernel
/-- Cell 3 at j = 1900: u = 11 + 1900*16 = 30411, B = 17516818, arrivals 116/151. -/
theorem cell3_arrivals :
    iter 116 17516818 = 1 ∧ iter 151 157651361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17516818 ↔ P 157651361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17516818 ≠ iter k 157651361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1900: u = 19 + 1900*32 = 60819, B = 35031826, arrivals 114/160. -/
theorem cell4_arrivals :
    iter 114 35031826 = 1 ∧ iter 160 315286433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35031826 ↔ P 315286433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 35031826 = iter 159 315286433 := by
  decide +kernel
/-- Cell 5 at j = 1900: u = 3 + 1900*64 = 121603, B = 70043410, arrivals 207/142. -/
theorem cell5_arrivals :
    iter 207 70043410 = 1 ∧ iter 142 630390689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70043410 ↔ P 630390689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70043410 ≠ iter k 630390689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1900: u = 99 + 1900*128 = 243299, B = 140140306, arrivals 119/135. -/
theorem cell6_arrivals :
    iter 119 140140306 = 1 ∧ iter 135 1261262753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140140306 ↔ P 1261262753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 140140306 = iter 134 1261262753 := by
  decide +kernel
/-- Cell 7 at j = 1900: u = 35 + 1900*256 = 486435, B = 280186642, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 280186642 = 1 ∧ iter 120 2521679777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280186642 ↔ P 2521679777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28050302. -/
theorem cell7_meet : iter 16 280186642 = iter 16 2521679777 := by
  decide +kernel
/-- Cell 8 at j = 1900: u = 419 + 1900*512 = 973219, B = 560574226, arrivals 121/80. -/
theorem cell8_arrivals :
    iter 121 560574226 = 1 ∧ iter 80 5045168033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560574226 ↔ P 5045168033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 560574226 ≠ iter k 5045168033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1900: u = 675 + 1900*1024 = 1946275, B = 1121054482, arrivals 211/165. -/
theorem cell9_arrivals :
    iter 211 1121054482 = 1 ∧ iter 165 10089490337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121054482 ↔ P 10089490337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 210, value 2. -/
theorem cell9_meet : iter 210 1121054482 = iter 210 10089490337 := by
  decide +kernel
/-- Cell 10 at j = 1900: u = 163 + 1900*2048 = 3891363, B = 2241425170, arrivals 74/166. -/
theorem cell10_arrivals :
    iter 74 2241425170 = 1 ∧ iter 166 20172826529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2241425170 ↔ P 20172826529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2241425170 = iter 165 20172826529 := by
  decide +kernel
/-- Cell 11 at j = 1900: u = 1187 + 1900*4096 = 7783587, B = 4483346194, arrivals 175/213. -/
theorem cell11_arrivals :
    iter 175 4483346194 = 1 ∧ iter 213 40350115745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4483346194 ↔ P 40350115745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 212, value 2. -/
theorem cell11_meet : iter 212 4483346194 = iter 212 40350115745 := by
  decide +kernel
/-- Cell 12 at j = 1900: u = 7331 + 1900*8192 = 15572131, B = 8969547538, arrivals 125/214. -/
theorem cell12_arrivals :
    iter 125 8969547538 = 1 ∧ iter 214 80725927841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8969547538 ↔ P 80725927841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8969547538 ≠ iter k 80725927841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1900: u = 3235 + 1900*16384 = 31132835, B = 17932513042, arrivals 142/126. -/
theorem cell13_arrivals :
    iter 142 17932513042 = 1 ∧ iter 126 161392617377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17932513042 ↔ P 161392617377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 2. -/
theorem cell13_meet : iter 141 17932513042 = iter 141 161392617377 := by
  decide +kernel
/-- Cell 14 at j = 1900: u = 11427 + 1900*32768 = 62270627, B = 35867881234, arrivals 216/127. -/
theorem cell14_arrivals :
    iter 216 35867881234 = 1 ∧ iter 127 322810931105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35867881234 ↔ P 322810931105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35867881234 ≠ iter k 322810931105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1900: u = 27811 + 1900*131072 = 249064611, B = 143461216018, arrivals 229/153. -/
theorem cell16_arrivals :
    iter 229 143461216018 = 1 ∧ iter 153 1291150944161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143461216018 ↔ P 1291150944161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 228, value 2. -/
theorem cell16_meet : iter 228 143461216018 = iter 228 1291150944161 := by
  decide +kernel
/-- Cell 17 at j = 1900: u = 224419 + 1900*262144 = 498298019, B = 287019659026, arrivals 130/219. -/
theorem cell17_arrivals :
    iter 130 287019659026 = 1 ∧ iter 219 2583176931233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287019659026 ↔ P 2583176931233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 287019659026 ≠ iter k 2583176931233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1900: u = 93347 + 1900*524288 = 996240547, B = 573834555154, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 573834555154 = 1 ∧ iter 147 5164510996385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573834555154 ↔ P 5164510996385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 142490. -/
theorem cell18_meet : iter 79 573834555154 = iter 79 5164510996385 := by
  decide +kernel
/-- Cell 28 at j = 1900: u = 409824419 + 1900*452984832 = 861081005219, B = 495982659006226, arrivals 271/206. -/
theorem cell28_arrivals :
    iter 271 495982659006226 = 1 ∧ iter 206 4463843931056033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495982659006226 ↔ P 4463843931056033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 495982659006226 ≠ iter k 4463843931056033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1900: [3, 5, 8, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17516818 ≠ iter k 157651361 ∧
    iter k 70043410 ≠ iter k 630390689 ∧
    iter k 560574226 ≠ iter k 5045168033 ∧
    iter k 8969547538 ≠ iter k 80725927841 ∧
    iter k 35867881234 ≠ iter k 322810931105 ∧
    iter k 287019659026 ≠ iter k 2583176931233 ∧
    iter k 495982659006226 ≠ iter k 4463843931056033 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1900
