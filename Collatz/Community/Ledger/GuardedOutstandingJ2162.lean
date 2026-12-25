set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2162.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2162, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2162 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2162.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2162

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










/-- Cell 0 at j = 2162: u = 0 + 2162*2 = 4324, B = 2490706, arrivals 161/126. -/
theorem cell0_arrivals :
    iter 161 2490706 = 1 ∧ iter 126 22416353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2490706 ↔ P 22416353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2490706 ≠ iter k 22416353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2162: u = 1 + 2162*4 = 8649, B = 4981906, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 4981906 = 1 ∧ iter 70 44837153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4981906 ↔ P 44837153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 78905. -/
theorem cell1_meet : iter 25 4981906 = iter 25 44837153 := by
  decide +kernel
/-- Cell 2 at j = 2162: u = 7 + 2162*8 = 17303, B = 9966610, arrivals 117/163. -/
theorem cell2_arrivals :
    iter 117 9966610 = 1 ∧ iter 163 89699489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9966610 ↔ P 89699489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 9966610 = iter 162 89699489 := by
  decide +kernel
/-- Cell 3 at j = 2162: u = 11 + 2162*16 = 34603, B = 19931410, arrivals 194/94. -/
theorem cell3_arrivals :
    iter 194 19931410 = 1 ∧ iter 94 179382689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19931410 ↔ P 179382689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 19931410 = iter 193 179382689 := by
  decide +kernel
/-- Cell 4 at j = 2162: u = 19 + 2162*32 = 69203, B = 39861010, arrivals 176/95. -/
theorem cell4_arrivals :
    iter 176 39861010 = 1 ∧ iter 95 358749089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39861010 ↔ P 358749089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39861010 ≠ iter k 358749089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2162: u = 3 + 2162*64 = 138371, B = 79701778, arrivals 204/120. -/
theorem cell5_arrivals :
    iter 204 79701778 = 1 ∧ iter 120 717316001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79701778 ↔ P 717316001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 203, value 2. -/
theorem cell5_meet : iter 203 79701778 = iter 203 717316001 := by
  decide +kernel
/-- Cell 6 at j = 2162: u = 99 + 2162*128 = 276835, B = 159457042, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 159457042 = 1 ∧ iter 97 1435113377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159457042 ↔ P 1435113377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 452. -/
theorem cell6_meet : iter 85 159457042 = iter 85 1435113377 := by
  decide +kernel
/-- Cell 7 at j = 2162: u = 35 + 2162*256 = 553507, B = 318820114, arrivals 252/252. -/
theorem cell7_arrivals :
    iter 252 318820114 = 1 ∧ iter 252 2869381025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318820114 ↔ P 2869381025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 86, value 8874650. -/
theorem cell7_meet : iter 86 318820114 = iter 86 2869381025 := by
  decide +kernel
/-- Cell 8 at j = 2162: u = 419 + 2162*512 = 1107363, B = 637841170, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 637841170 = 1 ∧ iter 131 5740570529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637841170 ↔ P 5740570529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 107757236. -/
theorem cell8_meet : iter 20 637841170 = iter 20 5740570529 := by
  decide +kernel
/-- Cell 9 at j = 2162: u = 675 + 2162*1024 = 2214563, B = 1275588370, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 1275588370 = 1 ∧ iter 181 11480295329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1275588370 ↔ P 11480295329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 22728368. -/
theorem cell9_meet : iter 28 1275588370 = iter 28 11480295329 := by
  decide +kernel
/-- Cell 10 at j = 2162: u = 163 + 2162*2048 = 4427939, B = 2550492946, arrivals 106/163. -/
theorem cell10_arrivals :
    iter 106 2550492946 = 1 ∧ iter 163 22954436513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2550492946 ↔ P 22954436513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2550492946 ≠ iter k 22954436513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2162: u = 1187 + 2162*4096 = 8856739, B = 5101481746, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 5101481746 = 1 ∧ iter 102 45913335713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5101481746 ↔ P 45913335713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 42707. -/
theorem cell11_meet : iter 66 5101481746 = iter 66 45913335713 := by
  decide +kernel
/-- Cell 12 at j = 2162: u = 7331 + 2162*8192 = 17718435, B = 10205818642, arrivals 135/138. -/
theorem cell12_arrivals :
    iter 135 10205818642 = 1 ∧ iter 138 91852367777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10205818642 ↔ P 91852367777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10205818642 ≠ iter k 91852367777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2162: u = 3235 + 2162*16384 = 35425443, B = 20405055250, arrivals 231/231. -/
theorem cell13_arrivals :
    iter 231 20405055250 = 1 ∧ iter 231 183645497249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20405055250 ↔ P 183645497249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 306767432. -/
theorem cell13_meet : iter 33 20405055250 = iter 33 183645497249 := by
  decide +kernel
/-- Cell 14 at j = 2162: u = 11427 + 2162*32768 = 70855843, B = 40812965650, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 40812965650 = 1 ∧ iter 137 367316690849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40812965650 ↔ P 367316690849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 10237844. -/
theorem cell14_meet : iter 50 40812965650 = iter 50 367316690849 := by
  decide +kernel
/-- Cell 16 at j = 2162: u = 27811 + 2162*131072 = 283405475, B = 163241553682, arrivals 196/234. -/
theorem cell16_arrivals :
    iter 196 163241553682 = 1 ∧ iter 234 1469173983137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163241553682 ↔ P 1469173983137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 163241553682 = iter 233 1469173983137 := by
  decide +kernel
/-- Cell 17 at j = 2162: u = 224419 + 2162*262144 = 566979747, B = 326580334354, arrivals 140/192. -/
theorem cell17_arrivals :
    iter 140 326580334354 = 1 ∧ iter 192 2939223009185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326580334354 ↔ P 2939223009185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 326580334354 = iter 191 2939223009185 := by
  decide +kernel
/-- Cell 18 at j = 2162: u = 93347 + 2162*524288 = 1133604003, B = 652955905810, arrivals 225/225. -/
theorem cell18_arrivals :
    iter 225 652955905810 = 1 ∧ iter 225 5876603152289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652955905810 ↔ P 5876603152289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 1423190. -/
theorem cell18_meet : iter 125 652955905810 = iter 125 5876603152289 := by
  decide +kernel
/-- Cell 28 at j = 2162: u = 409824419 + 2162*452984832 = 979763031203, B = 564343505973010, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 564343505973010 = 1 ∧ iter 222 5079091553757089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564343505973010 ↔ P 5079091553757089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 89, value 99762338. -/
theorem cell28_meet : iter 89 564343505973010 = iter 89 5079091553757089 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2162: [0, 4, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2490706 ≠ iter k 22416353 ∧
    iter k 39861010 ≠ iter k 358749089 ∧
    iter k 2550492946 ≠ iter k 22954436513 ∧
    iter k 10205818642 ≠ iter k 91852367777 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2162
