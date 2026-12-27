set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 614.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 614, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 614 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 614.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ614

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










/-- Cell 0 at j = 614: u = 0 + 614*2 = 1228, B = 707410, arrivals 72/137. -/
theorem cell0_arrivals :
    iter 72 707410 = 1 ∧ iter 137 6366689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707410 ↔ P 6366689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 707410 ≠ iter k 6366689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 614: u = 1 + 614*4 = 2457, B = 1415314, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 1415314 = 1 ∧ iter 100 12737825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1415314 ↔ P 12737825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 340445. -/
theorem cell1_meet : iter 29 1415314 = iter 29 12737825 := by
  decide +kernel
/-- Cell 2 at j = 614: u = 7 + 614*8 = 4919, B = 2833426, arrivals 112/139. -/
theorem cell2_arrivals :
    iter 112 2833426 = 1 ∧ iter 139 25500833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2833426 ↔ P 25500833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2833426 ≠ iter k 25500833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 614: u = 11 + 614*16 = 9835, B = 5665042, arrivals 75/132. -/
theorem cell3_arrivals :
    iter 75 5665042 = 1 ∧ iter 132 50985377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5665042 ↔ P 50985377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5665042 ≠ iter k 50985377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 614: u = 19 + 614*32 = 19667, B = 11328274, arrivals 103/179. -/
theorem cell4_arrivals :
    iter 103 11328274 = 1 ∧ iter 179 101954465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11328274 ↔ P 101954465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 11328274 = iter 178 101954465 := by
  decide +kernel
/-- Cell 5 at j = 614: u = 3 + 614*64 = 39299, B = 22636306, arrivals 77/77. -/
theorem cell5_arrivals :
    iter 77 22636306 = 1 ∧ iter 77 203726753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22636306 ↔ P 203726753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 38. -/
theorem cell5_meet : iter 62 22636306 = iter 62 203726753 := by
  decide +kernel
/-- Cell 6 at j = 614: u = 99 + 614*128 = 78691, B = 45326098, arrivals 135/246. -/
theorem cell6_arrivals :
    iter 135 45326098 = 1 ∧ iter 246 407934881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45326098 ↔ P 407934881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 45326098 ≠ iter k 407934881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 614: u = 35 + 614*256 = 157219, B = 90558226, arrivals 155/60. -/
theorem cell7_arrivals :
    iter 155 90558226 = 1 ∧ iter 60 815024033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90558226 ↔ P 815024033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 90558226 ≠ iter k 815024033 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 614: u = 419 + 614*512 = 314787, B = 181317394, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 181317394 = 1 ∧ iter 107 1631856545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181317394 ↔ P 1631856545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 344. -/
theorem cell8_meet : iter 84 181317394 = iter 84 1631856545 := by
  decide +kernel
/-- Cell 9 at j = 614: u = 675 + 614*1024 = 629411, B = 362540818, arrivals 100/176. -/
theorem cell9_arrivals :
    iter 100 362540818 = 1 ∧ iter 176 3262867361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362540818 ↔ P 3262867361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 362540818 = iter 175 3262867361 := by
  decide +kernel
/-- Cell 10 at j = 614: u = 163 + 614*2048 = 1257635, B = 724397842, arrivals 147/120. -/
theorem cell10_arrivals :
    iter 147 724397842 = 1 ∧ iter 120 6519580577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724397842 ↔ P 6519580577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 724397842 ≠ iter k 6519580577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 614: u = 1187 + 614*4096 = 2516131, B = 1449291538, arrivals 83/83. -/
theorem cell11_arrivals :
    iter 83 1449291538 = 1 ∧ iter 83 13043623841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1449291538 ↔ P 13043623841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 19367552. -/
theorem cell11_meet : iter 30 1449291538 = iter 30 13043623841 := by
  decide +kernel
/-- Cell 12 at j = 614: u = 7331 + 614*8192 = 5037219, B = 2901438226, arrivals 168/168. -/
theorem cell12_arrivals :
    iter 168 2901438226 = 1 ∧ iter 168 26112944033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2901438226 ↔ P 26112944033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 345431. -/
theorem cell12_meet : iter 59 2901438226 = iter 59 26112944033 := by
  decide +kernel
/-- Cell 13 at j = 614: u = 3235 + 614*16384 = 10063011, B = 5796294418, arrivals 161/188. -/
theorem cell13_arrivals :
    iter 161 5796294418 = 1 ∧ iter 188 52166649761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5796294418 ↔ P 52166649761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5796294418 ≠ iter k 52166649761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 614: u = 11427 + 614*32768 = 20130979, B = 11595443986, arrivals 254/254. -/
theorem cell14_arrivals :
    iter 254 11595443986 = 1 ∧ iter 254 104358995873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11595443986 ↔ P 104358995873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 290. -/
theorem cell14_meet : iter 179 11595443986 = iter 179 104358995873 := by
  decide +kernel
/-- Cell 16 at j = 614: u = 27811 + 614*131072 = 80506019, B = 46371467026, arrivals 91/172. -/
theorem cell16_arrivals :
    iter 91 46371467026 = 1 ∧ iter 172 417343203233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46371467026 ↔ P 417343203233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 46371467026 ≠ iter k 417343203233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 614: u = 224419 + 614*262144 = 161180835, B = 92840161042, arrivals 89/276. -/
theorem cell17_arrivals :
    iter 89 92840161042 = 1 ∧ iter 276 835561449377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92840161042 ↔ P 835561449377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 92840161042 ≠ iter k 835561449377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 614: u = 93347 + 614*524288 = 322006179, B = 185475559186, arrivals 155/166. -/
theorem cell18_arrivals :
    iter 155 185475559186 = 1 ∧ iter 166 1669280032673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185475559186 ↔ P 1669280032673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 185475559186 ≠ iter k 1669280032673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 614: u = 409824419 + 614*452984832 = 278542511267, B = 160440486489874, arrivals 274/274. -/
theorem cell28_arrivals :
    iter 274 160440486489874 = 1 ∧ iter 274 1443964378408865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160440486489874 ↔ P 1443964378408865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 27440. -/
theorem cell28_meet : iter 248 160440486489874 = iter 248 1443964378408865 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 614: [0, 2, 3, 6, 7, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 707410 ≠ iter k 6366689 ∧
    iter k 2833426 ≠ iter k 25500833 ∧
    iter k 5665042 ≠ iter k 50985377 ∧
    iter k 45326098 ≠ iter k 407934881 ∧
    iter k 90558226 ≠ iter k 815024033 ∧
    iter k 724397842 ≠ iter k 6519580577 ∧
    iter k 5796294418 ≠ iter k 52166649761 ∧
    iter k 46371467026 ≠ iter k 417343203233 ∧
    iter k 92840161042 ≠ iter k 835561449377 ∧
    iter k 185475559186 ≠ iter k 1669280032673 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ614
