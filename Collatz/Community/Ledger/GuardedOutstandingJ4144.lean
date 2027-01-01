set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4144.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4144, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4144 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4144.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4144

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










/-- Cell 0 at j = 4144: u = 0 + 4144*2 = 8288, B = 4773970, arrivals 70/108. -/
theorem cell0_arrivals :
    iter 70 4773970 = 1 ∧ iter 108 42965729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4773970 ↔ P 42965729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 4773970 = iter 107 42965729 := by
  decide +kernel
/-- Cell 1 at j = 4144: u = 1 + 4144*4 = 16577, B = 9548434, arrivals 109/71. -/
theorem cell1_arrivals :
    iter 109 9548434 = 1 ∧ iter 71 85935905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9548434 ↔ P 85935905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 9548434 = iter 108 85935905 := by
  decide +kernel
/-- Cell 2 at j = 4144: u = 7 + 4144*8 = 33159, B = 19099666, arrivals 110/99. -/
theorem cell2_arrivals :
    iter 110 19099666 = 1 ∧ iter 99 171896993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19099666 ↔ P 171896993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19099666 ≠ iter k 171896993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4144: u = 11 + 4144*16 = 66315, B = 38197522, arrivals 138/130. -/
theorem cell3_arrivals :
    iter 138 38197522 = 1 ∧ iter 130 343777697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38197522 ↔ P 343777697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 38197522 = iter 137 343777697 := by
  decide +kernel
/-- Cell 4 at j = 4144: u = 19 + 4144*32 = 132627, B = 76393234, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 76393234 = 1 ∧ iter 150 687539105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76393234 ↔ P 687539105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 64676. -/
theorem cell4_meet : iter 53 76393234 = iter 53 687539105 := by
  decide +kernel
/-- Cell 5 at j = 4144: u = 3 + 4144*64 = 265219, B = 152766226, arrivals 243/140. -/
theorem cell5_arrivals :
    iter 243 152766226 = 1 ∧ iter 140 1374896033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152766226 ↔ P 1374896033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152766226 ≠ iter k 1374896033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4144: u = 99 + 4144*128 = 530531, B = 305585938, arrivals 133/125. -/
theorem cell6_arrivals :
    iter 133 305585938 = 1 ∧ iter 125 2750273441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305585938 ↔ P 2750273441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 305585938 = iter 132 2750273441 := by
  decide +kernel
/-- Cell 7 at j = 4144: u = 35 + 4144*256 = 1060899, B = 611077906, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 611077906 = 1 ∧ iter 115 5499701153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611077906 ↔ P 5499701153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61176791. -/
theorem cell7_meet : iter 16 611077906 = iter 16 5499701153 := by
  decide +kernel
/-- Cell 8 at j = 4144: u = 419 + 4144*512 = 2122147, B = 1222356754, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 1222356754 = 1 ∧ iter 81 11001210785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222356754 ↔ P 11001210785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 91780274. -/
theorem cell8_meet : iter 18 1222356754 = iter 18 11001210785 := by
  decide +kernel
/-- Cell 9 at j = 4144: u = 675 + 4144*1024 = 4244131, B = 2444619538, arrivals 155/144. -/
theorem cell9_arrivals :
    iter 155 2444619538 = 1 ∧ iter 144 22001575841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2444619538 ↔ P 22001575841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2444619538 ≠ iter k 22001575841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4144: u = 163 + 4144*2048 = 8487075, B = 4888555282, arrivals 80/191. -/
theorem cell10_arrivals :
    iter 80 4888555282 = 1 ∧ iter 191 43996997537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4888555282 ↔ P 43996997537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4888555282 ≠ iter k 43996997537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4144: u = 1187 + 4144*4096 = 16975011, B = 9777606418, arrivals 84/108. -/
theorem cell11_arrivals :
    iter 84 9777606418 = 1 ∧ iter 108 87998457761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9777606418 ↔ P 87998457761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 2. -/
theorem cell11_meet : iter 107 9777606418 = iter 107 87998457761 := by
  decide +kernel
/-- Cell 12 at j = 4144: u = 7331 + 4144*8192 = 33954979, B = 19558067986, arrivals 85/231. -/
theorem cell12_arrivals :
    iter 85 19558067986 = 1 ∧ iter 231 176022611873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19558067986 ↔ P 176022611873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 19558067986 = iter 230 176022611873 := by
  decide +kernel
/-- Cell 13 at j = 4144: u = 3235 + 4144*16384 = 67898531, B = 39109553938, arrivals 251/270. -/
theorem cell13_arrivals :
    iter 251 39109553938 = 1 ∧ iter 270 351985985441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39109553938 ↔ P 351985985441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39109553938 ≠ iter k 351985985441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4144: u = 11427 + 4144*32768 = 135802019, B = 78221963026, arrivals 122/133. -/
theorem cell14_arrivals :
    iter 122 78221963026 = 1 ∧ iter 133 703997667233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78221963026 ↔ P 703997667233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78221963026 ≠ iter k 703997667233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4144: u = 27811 + 4144*131072 = 543190179, B = 312877543186, arrivals 151/197. -/
theorem cell16_arrivals :
    iter 151 312877543186 = 1 ∧ iter 197 2815897888673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312877543186 ↔ P 2815897888673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 312877543186 = iter 196 2815897888673 := by
  decide +kernel
/-- Cell 17 at j = 4144: u = 224419 + 4144*262144 = 1086549155, B = 625852313362, arrivals 163/228. -/
theorem cell17_arrivals :
    iter 163 625852313362 = 1 ∧ iter 228 5632670820257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625852313362 ↔ P 5632670820257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 625852313362 ≠ iter k 5632670820257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4144: u = 93347 + 4144*524288 = 2172742819, B = 1251499863826, arrivals 145/126. -/
theorem cell18_arrivals :
    iter 145 1251499863826 = 1 ∧ iter 126 11263498774433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251499863826 ↔ P 11263498774433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1251499863826 ≠ iter k 11263498774433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4144: u = 409824419 + 4144*452984832 = 1877578968227, B = 1081485485698834, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 1081485485698834 = 1 ∧ iter 242 9733369371289505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081485485698834 ↔ P 9733369371289505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 14306217671. -/
theorem cell28_meet : iter 59 1081485485698834 = iter 59 9733369371289505 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4144: [2, 5, 9, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19099666 ≠ iter k 171896993 ∧
    iter k 152766226 ≠ iter k 1374896033 ∧
    iter k 2444619538 ≠ iter k 22001575841 ∧
    iter k 4888555282 ≠ iter k 43996997537 ∧
    iter k 39109553938 ≠ iter k 351985985441 ∧
    iter k 78221963026 ≠ iter k 703997667233 ∧
    iter k 625852313362 ≠ iter k 5632670820257 ∧
    iter k 1251499863826 ≠ iter k 11263498774433 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4144
