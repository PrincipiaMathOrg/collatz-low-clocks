set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4099.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4099, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4099 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4099.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4099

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










/-- Cell 0 at j = 4099: u = 0 + 4099*2 = 8198, B = 4722130, arrivals 70/89. -/
theorem cell0_arrivals :
    iter 70 4722130 = 1 ∧ iter 89 42499169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4722130 ↔ P 42499169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4722130 ≠ iter k 42499169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4099: u = 1 + 4099*4 = 16397, B = 9444754, arrivals 71/120. -/
theorem cell1_arrivals :
    iter 71 9444754 = 1 ∧ iter 120 85002785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9444754 ↔ P 85002785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9444754 ≠ iter k 85002785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4099: u = 7 + 4099*8 = 32799, B = 18892306, arrivals 194/121. -/
theorem cell2_arrivals :
    iter 194 18892306 = 1 ∧ iter 121 170030753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18892306 ↔ P 170030753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18892306 ≠ iter k 170030753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4099: u = 11 + 4099*16 = 65595, B = 37782802, arrivals 176/92. -/
theorem cell3_arrivals :
    iter 176 37782802 = 1 ∧ iter 92 340045217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37782802 ↔ P 340045217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 37782802 = iter 175 340045217 := by
  decide +kernel
/-- Cell 4 at j = 4099: u = 19 + 4099*32 = 131187, B = 75563794, arrivals 158/158. -/
theorem cell4_arrivals :
    iter 158 75563794 = 1 ∧ iter 158 680074145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75563794 ↔ P 680074145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 2875547. -/
theorem cell4_meet : iter 38 75563794 = iter 38 680074145 := by
  decide +kernel
/-- Cell 5 at j = 4099: u = 3 + 4099*64 = 262339, B = 151107346, arrivals 178/124. -/
theorem cell5_arrivals :
    iter 178 151107346 = 1 ∧ iter 124 1359966113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151107346 ↔ P 1359966113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 151107346 = iter 177 1359966113 := by
  decide +kernel
/-- Cell 6 at j = 4099: u = 99 + 4099*128 = 524771, B = 302268178, arrivals 198/198. -/
theorem cell6_arrivals :
    iter 198 302268178 = 1 ∧ iter 198 2720413601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302268178 ↔ P 2720413601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 69016070. -/
theorem cell6_meet : iter 37 302268178 = iter 37 2720413601 := by
  decide +kernel
/-- Cell 7 at j = 4099: u = 35 + 4099*256 = 1049379, B = 604442386, arrivals 126/180. -/
theorem cell7_arrivals :
    iter 126 604442386 = 1 ∧ iter 180 5439981473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604442386 ↔ P 5439981473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 604442386 = iter 179 5439981473 := by
  decide +kernel
/-- Cell 8 at j = 4099: u = 419 + 4099*512 = 2099107, B = 1209085714, arrivals 200/238. -/
theorem cell8_arrivals :
    iter 200 1209085714 = 1 ∧ iter 238 10881771425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209085714 ↔ P 10881771425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 237, value 2. -/
theorem cell8_meet : iter 237 1209085714 = iter 237 10881771425 := by
  decide +kernel
/-- Cell 9 at j = 4099: u = 675 + 4099*1024 = 4198051, B = 2418077458, arrivals 136/239. -/
theorem cell9_arrivals :
    iter 136 2418077458 = 1 ∧ iter 239 21762697121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2418077458 ↔ P 21762697121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2418077458 ≠ iter k 21762697121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4099: u = 163 + 4099*2048 = 8394915, B = 4835471122, arrivals 99/99. -/
theorem cell10_arrivals :
    iter 99 4835471122 = 1 ∧ iter 99 43519240097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4835471122 ↔ P 43519240097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 42644. -/
theorem cell10_meet : iter 58 4835471122 = iter 58 43519240097 := by
  decide +kernel
/-- Cell 11 at j = 4099: u = 1187 + 4099*4096 = 16790691, B = 9671438098, arrivals 130/203. -/
theorem cell11_arrivals :
    iter 130 9671438098 = 1 ∧ iter 203 87042942881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9671438098 ↔ P 87042942881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9671438098 ≠ iter k 87042942881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4099: u = 7331 + 4099*8192 = 33586339, B = 19345731346, arrivals 250/131. -/
theorem cell12_arrivals :
    iter 250 19345731346 = 1 ∧ iter 131 174111582113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19345731346 ↔ P 174111582113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19345731346 ≠ iter k 174111582113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4099: u = 3235 + 4099*16384 = 67161251, B = 38684880658, arrivals 243/243. -/
theorem cell13_arrivals :
    iter 243 38684880658 = 1 ∧ iter 243 348163925921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38684880658 ↔ P 348163925921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 52460867. -/
theorem cell13_meet : iter 65 38684880658 = iter 65 348163925921 := by
  decide +kernel
/-- Cell 14 at j = 4099: u = 11427 + 4099*32768 = 134327459, B = 77372616466, arrivals 133/263. -/
theorem cell14_arrivals :
    iter 133 77372616466 = 1 ∧ iter 263 696353548193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77372616466 ↔ P 696353548193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 262, value 2. -/
theorem cell14_meet : iter 262 77372616466 = iter 262 696353548193 := by
  decide +kernel
/-- Cell 16 at j = 4099: u = 27811 + 4099*131072 = 537291939, B = 309480156946, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 309480156946 = 1 ∧ iter 189 2785321412513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309480156946 ↔ P 2785321412513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 55267616. -/
theorem cell16_meet : iter 60 309480156946 = iter 60 2785321412513 := by
  decide +kernel
/-- Cell 17 at j = 4099: u = 224419 + 4099*262144 = 1074752675, B = 619057540882, arrivals 190/190. -/
theorem cell17_arrivals :
    iter 190 619057540882 = 1 ∧ iter 190 5571517867937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619057540882 ↔ P 5571517867937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 42167. -/
theorem cell17_meet : iter 130 619057540882 = iter 130 5571517867937 := by
  decide +kernel
/-- Cell 18 at j = 4099: u = 93347 + 4099*524288 = 2149149859, B = 1237910318866, arrivals 172/248. -/
theorem cell18_arrivals :
    iter 172 1237910318866 = 1 ∧ iter 248 11141192869793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237910318866 ↔ P 11141192869793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1237910318866 = iter 247 11141192869793 := by
  decide +kernel
/-- Cell 28 at j = 4099: u = 409824419 + 4099*452984832 = 1857194650787, B = 1069744118853394, arrivals 142/223. -/
theorem cell28_arrivals :
    iter 142 1069744118853394 = 1 ∧ iter 223 9627697069680545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069744118853394 ↔ P 9627697069680545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1069744118853394 ≠ iter k 9627697069680545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4099: [0, 1, 2, 9, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4722130 ≠ iter k 42499169 ∧
    iter k 9444754 ≠ iter k 85002785 ∧
    iter k 18892306 ≠ iter k 170030753 ∧
    iter k 2418077458 ≠ iter k 21762697121 ∧
    iter k 9671438098 ≠ iter k 87042942881 ∧
    iter k 19345731346 ≠ iter k 174111582113 ∧
    iter k 1069744118853394 ≠ iter k 9627697069680545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4099
