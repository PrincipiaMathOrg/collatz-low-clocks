set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 218.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 218, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 218 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 218.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ218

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










/-- Cell 0 at j = 218: u = 0 + 218*2 = 436, B = 251218, arrivals 156/91. -/
theorem cell0_arrivals :
    iter 156 251218 = 1 ∧ iter 91 2260961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251218 ↔ P 2260961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 251218 ≠ iter k 2260961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 218: u = 1 + 218*4 = 873, B = 502930, arrivals 62/92. -/
theorem cell1_arrivals :
    iter 62 502930 = 1 ∧ iter 92 4526369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502930 ↔ P 4526369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 502930 = iter 91 4526369 := by
  decide +kernel
/-- Cell 2 at j = 218: u = 7 + 218*8 = 1751, B = 1008658, arrivals 101/82. -/
theorem cell2_arrivals :
    iter 101 1008658 = 1 ∧ iter 82 9077921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008658 ↔ P 9077921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1008658 ≠ iter k 9077921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 218: u = 11 + 218*16 = 3499, B = 2015506, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 2015506 = 1 ∧ iter 91 18139553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2015506 ↔ P 18139553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 1199. -/
theorem cell3_meet : iter 44 2015506 = iter 44 18139553 := by
  decide +kernel
/-- Cell 4 at j = 218: u = 19 + 218*32 = 6995, B = 4029202, arrivals 65/130. -/
theorem cell4_arrivals :
    iter 65 4029202 = 1 ∧ iter 130 36262817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4029202 ↔ P 36262817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4029202 ≠ iter k 36262817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 218: u = 3 + 218*64 = 13955, B = 8038162, arrivals 96/131. -/
theorem cell5_arrivals :
    iter 96 8038162 = 1 ∧ iter 131 72343457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8038162 ↔ P 72343457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8038162 ≠ iter k 72343457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 218: u = 99 + 218*128 = 28003, B = 16129810, arrivals 132/124. -/
theorem cell6_arrivals :
    iter 132 16129810 = 1 ∧ iter 124 145168289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16129810 ↔ P 145168289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 16129810 = iter 131 145168289 := by
  decide +kernel
/-- Cell 7 at j = 218: u = 35 + 218*256 = 55843, B = 32165650, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 32165650 = 1 ∧ iter 95 289490849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32165650 ↔ P 289490849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 30224. -/
theorem cell7_meet : iter 37 32165650 = iter 37 289490849 := by
  decide +kernel
/-- Cell 8 at j = 218: u = 419 + 218*512 = 112035, B = 64532242, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 64532242 = 1 ∧ iter 126 580790177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64532242 ↔ P 580790177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 5174246. -/
theorem cell8_meet : iter 29 64532242 = iter 29 580790177 := by
  decide +kernel
/-- Cell 9 at j = 218: u = 675 + 218*1024 = 223907, B = 128970514, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 128970514 = 1 ∧ iter 135 1160734625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128970514 ↔ P 1160734625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 29447489. -/
theorem cell9_meet : iter 37 128970514 = iter 37 1160734625 := by
  decide +kernel
/-- Cell 10 at j = 218: u = 163 + 218*2048 = 446627, B = 257257234, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 257257234 = 1 ∧ iter 109 2315315105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257257234 ↔ P 2315315105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 145199. -/
theorem cell10_meet : iter 52 257257234 = iter 52 2315315105 := by
  decide +kernel
/-- Cell 11 at j = 218: u = 1187 + 218*4096 = 894115, B = 515010322, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 515010322 = 1 ∧ iter 121 4635092897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515010322 ↔ P 4635092897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 36335. -/
theorem cell11_meet : iter 55 515010322 = iter 55 4635092897 := by
  decide +kernel
/-- Cell 12 at j = 218: u = 7331 + 218*8192 = 1793187, B = 1032875794, arrivals 168/222. -/
theorem cell12_arrivals :
    iter 168 1032875794 = 1 ∧ iter 222 9295882145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032875794 ↔ P 9295882145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 1032875794 = iter 221 9295882145 := by
  decide +kernel
/-- Cell 13 at j = 218: u = 3235 + 218*16384 = 3574947, B = 2059169554, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 2059169554 = 1 ∧ iter 177 18532525985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2059169554 ↔ P 18532525985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 26210. -/
theorem cell13_meet : iter 86 2059169554 = iter 86 18532525985 := by
  decide +kernel
/-- Cell 14 at j = 218: u = 11427 + 218*32768 = 7154851, B = 4121194258, arrivals 102/124. -/
theorem cell14_arrivals :
    iter 102 4121194258 = 1 ∧ iter 124 37090748321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4121194258 ↔ P 37090748321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 2. -/
theorem cell14_meet : iter 123 4121194258 = iter 123 37090748321 := by
  decide +kernel
/-- Cell 16 at j = 218: u = 27811 + 218*131072 = 28601507, B = 16474468114, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 16474468114 = 1 ∧ iter 161 148270213025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16474468114 ↔ P 148270213025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 25859. -/
theorem cell16_meet : iter 70 16474468114 = iter 70 148270213025 := by
  decide +kernel
/-- Cell 17 at j = 218: u = 224419 + 218*262144 = 57371811, B = 33046163218, arrivals 97/97. -/
theorem cell17_arrivals :
    iter 97 33046163218 = 1 ∧ iter 97 297415468961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33046163218 ↔ P 297415468961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 1554293. -/
theorem cell17_meet : iter 54 33046163218 = iter 54 297415468961 := by
  decide +kernel
/-- Cell 18 at j = 218: u = 93347 + 218*524288 = 114388131, B = 65887563538, arrivals 182/228. -/
theorem cell18_arrivals :
    iter 182 65887563538 = 1 ∧ iter 228 592988071841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65887563538 ↔ P 592988071841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 65887563538 = iter 227 592988071841 := by
  decide +kernel
/-- Cell 28 at j = 218: u = 409824419 + 218*452984832 = 99160517795, B = 57116458250002, arrivals 111/225. -/
theorem cell28_arrivals :
    iter 111 57116458250002 = 1 ∧ iter 225 514048124250017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57116458250002 ↔ P 514048124250017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 57116458250002 = iter 224 514048124250017 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 218: [0, 2, 4, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 251218 ≠ iter k 2260961 ∧
    iter k 1008658 ≠ iter k 9077921 ∧
    iter k 4029202 ≠ iter k 36262817 ∧
    iter k 8038162 ≠ iter k 72343457 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ218
