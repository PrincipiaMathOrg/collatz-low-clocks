set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3861.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3861, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3861 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3861.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3861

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










/-- Cell 0 at j = 3861: u = 0 + 3861*2 = 7722, B = 4447954, arrivals 119/62. -/
theorem cell0_arrivals :
    iter 119 4447954 = 1 ∧ iter 62 40031585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4447954 ↔ P 40031585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4447954 ≠ iter k 40031585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3861: u = 1 + 3861*4 = 15445, B = 8896402, arrivals 128/204. -/
theorem cell1_arrivals :
    iter 128 8896402 = 1 ∧ iter 204 80067617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8896402 ↔ P 80067617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 8896402 = iter 203 80067617 := by
  decide +kernel
/-- Cell 2 at j = 3861: u = 7 + 3861*8 = 30895, B = 17795602, arrivals 113/186. -/
theorem cell2_arrivals :
    iter 113 17795602 = 1 ∧ iter 186 160160417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17795602 ↔ P 160160417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17795602 ≠ iter k 160160417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3861: u = 11 + 3861*16 = 61787, B = 35589394, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 35589394 = 1 ∧ iter 98 320304545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35589394 ↔ P 320304545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 1605143. -/
theorem cell3_meet : iter 33 35589394 = iter 33 320304545 := by
  decide +kernel
/-- Cell 4 at j = 3861: u = 19 + 3861*32 = 123571, B = 71176978, arrivals 199/85. -/
theorem cell4_arrivals :
    iter 199 71176978 = 1 ∧ iter 85 640592801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71176978 ↔ P 640592801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 71176978 = iter 198 640592801 := by
  decide +kernel
/-- Cell 5 at j = 3861: u = 3 + 3861*64 = 247107, B = 142333714, arrivals 216/100. -/
theorem cell5_arrivals :
    iter 216 142333714 = 1 ∧ iter 100 1281003425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142333714 ↔ P 1281003425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 142333714 = iter 215 1281003425 := by
  decide +kernel
/-- Cell 6 at j = 3861: u = 99 + 3861*128 = 494307, B = 284720914, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 284720914 = 1 ∧ iter 133 2562488225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284720914 ↔ P 2562488225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 95, value 1721. -/
theorem cell6_meet : iter 95 284720914 = iter 95 2562488225 := by
  decide +kernel
/-- Cell 7 at j = 3861: u = 35 + 3861*256 = 988451, B = 569347858, arrivals 164/102. -/
theorem cell7_arrivals :
    iter 164 569347858 = 1 ∧ iter 102 5124130721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569347858 ↔ P 5124130721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 569347858 = iter 163 5124130721 := by
  decide +kernel
/-- Cell 8 at j = 3861: u = 419 + 3861*512 = 1977251, B = 1138896658, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1138896658 = 1 ∧ iter 192 10250069921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138896658 ↔ P 10250069921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 48101456. -/
theorem cell8_meet : iter 22 1138896658 = iter 22 10250069921 := by
  decide +kernel
/-- Cell 9 at j = 3861: u = 675 + 3861*1024 = 3954339, B = 2277699346, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2277699346 = 1 ∧ iter 104 20499294113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2277699346 ↔ P 20499294113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 120521. -/
theorem cell9_meet : iter 57 2277699346 = iter 57 20499294113 := by
  decide +kernel
/-- Cell 10 at j = 3861: u = 163 + 3861*2048 = 7907491, B = 4554714898, arrivals 213/213. -/
theorem cell10_arrivals :
    iter 213 4554714898 = 1 ∧ iter 213 40992434081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4554714898 ↔ P 40992434081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 125. -/
theorem cell10_meet : iter 144 4554714898 = iter 144 40992434081 := by
  decide +kernel
/-- Cell 11 at j = 3861: u = 1187 + 3861*4096 = 15815843, B = 9109925650, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 9109925650 = 1 ∧ iter 168 81989330849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9109925650 ↔ P 81989330849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 115558022. -/
theorem cell11_meet : iter 38 9109925650 = iter 38 81989330849 := by
  decide +kernel
/-- Cell 12 at j = 3861: u = 7331 + 3861*8192 = 31636643, B = 18222706450, arrivals 131/139. -/
theorem cell12_arrivals :
    iter 131 18222706450 = 1 ∧ iter 139 164004358049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18222706450 ↔ P 164004358049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 18222706450 = iter 138 164004358049 := by
  decide +kernel
/-- Cell 13 at j = 3861: u = 3235 + 3861*16384 = 63261859, B = 36438830866, arrivals 159/108. -/
theorem cell13_arrivals :
    iter 159 36438830866 = 1 ∧ iter 108 327949477793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36438830866 ↔ P 327949477793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36438830866 ≠ iter k 327949477793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3861: u = 11427 + 3861*32768 = 126528675, B = 72880516882, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 72880516882 = 1 ∧ iter 217 655924651937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72880516882 ↔ P 655924651937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 52770899. -/
theorem cell14_meet : iter 77 72880516882 = iter 77 655924651937 := by
  decide +kernel
/-- Cell 16 at j = 3861: u = 27811 + 3861*131072 = 506096803, B = 291511758610, arrivals 219/200. -/
theorem cell16_arrivals :
    iter 219 291511758610 = 1 ∧ iter 200 2623605827489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291511758610 ↔ P 2623605827489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 291511758610 ≠ iter k 2623605827489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3861: u = 224419 + 3861*262144 = 1012362403, B = 583120744210, arrivals 212/112. -/
theorem cell17_arrivals :
    iter 212 583120744210 = 1 ∧ iter 112 5248086697889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583120744210 ↔ P 5248086697889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 583120744210 = iter 211 5248086697889 := by
  decide +kernel
/-- Cell 18 at j = 3861: u = 93347 + 3861*524288 = 2024369315, B = 1166036725522, arrivals 145/221. -/
theorem cell18_arrivals :
    iter 145 1166036725522 = 1 ∧ iter 221 10494330529697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166036725522 ↔ P 10494330529697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1166036725522 = iter 220 10494330529697 := by
  decide +kernel
/-- Cell 28 at j = 3861: u = 409824419 + 3861*452984832 = 1749384260771, B = 1007645334204178, arrivals 234/245. -/
theorem cell28_arrivals :
    iter 234 1007645334204178 = 1 ∧ iter 245 9068808007837601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007645334204178 ↔ P 9068808007837601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1007645334204178 ≠ iter k 9068808007837601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3861: [0, 2, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4447954 ≠ iter k 40031585 ∧
    iter k 17795602 ≠ iter k 160160417 ∧
    iter k 36438830866 ≠ iter k 327949477793 ∧
    iter k 291511758610 ≠ iter k 2623605827489 ∧
    iter k 1007645334204178 ≠ iter k 9068808007837601 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3861
