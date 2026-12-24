set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1794.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1794, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1794 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1794.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1794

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










/-- Cell 0 at j = 1794: u = 0 + 1794*2 = 3588, B = 2066770, arrivals 167/137. -/
theorem cell0_arrivals :
    iter 167 2066770 = 1 ∧ iter 137 18600929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2066770 ↔ P 18600929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 166, value 2. -/
theorem cell0_meet : iter 166 2066770 = iter 166 18600929 := by
  decide +kernel
/-- Cell 1 at j = 1794: u = 1 + 1794*4 = 7177, B = 4134034, arrivals 111/73. -/
theorem cell1_arrivals :
    iter 111 4134034 = 1 ∧ iter 73 37206305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4134034 ↔ P 37206305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 4134034 = iter 110 37206305 := by
  decide +kernel
/-- Cell 2 at j = 1794: u = 7 + 1794*8 = 14359, B = 8270866, arrivals 112/150. -/
theorem cell2_arrivals :
    iter 112 8270866 = 1 ∧ iter 150 74437793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8270866 ↔ P 74437793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8270866 = iter 149 74437793 := by
  decide +kernel
/-- Cell 3 at j = 1794: u = 11 + 1794*16 = 28715, B = 16539922, arrivals 124/113. -/
theorem cell3_arrivals :
    iter 124 16539922 = 1 ∧ iter 113 148859297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16539922 ↔ P 148859297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16539922 ≠ iter k 148859297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1794: u = 19 + 1794*32 = 57427, B = 33078034, arrivals 76/114. -/
theorem cell4_arrivals :
    iter 76 33078034 = 1 ∧ iter 114 297702305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33078034 ↔ P 297702305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 33078034 = iter 113 297702305 := by
  decide +kernel
/-- Cell 5 at j = 1794: u = 3 + 1794*64 = 114819, B = 66135826, arrivals 115/153. -/
theorem cell5_arrivals :
    iter 115 66135826 = 1 ∧ iter 153 595222433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66135826 ↔ P 595222433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 66135826 = iter 152 595222433 := by
  decide +kernel
/-- Cell 6 at j = 1794: u = 99 + 1794*128 = 229731, B = 132325138, arrivals 116/135. -/
theorem cell6_arrivals :
    iter 116 132325138 = 1 ∧ iter 135 1190926241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132325138 ↔ P 1190926241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 132325138 ≠ iter k 1190926241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1794: u = 35 + 1794*256 = 459299, B = 264556306, arrivals 117/47. -/
theorem cell7_arrivals :
    iter 117 264556306 = 1 ∧ iter 47 2381006753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264556306 ↔ P 2381006753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 264556306 = iter 116 2381006753 := by
  decide +kernel
/-- Cell 8 at j = 1794: u = 419 + 1794*512 = 918947, B = 529313554, arrivals 145/202. -/
theorem cell8_arrivals :
    iter 145 529313554 = 1 ∧ iter 202 4763821985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529313554 ↔ P 4763821985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 529313554 ≠ iter k 4763821985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1794: u = 675 + 1794*1024 = 1837731, B = 1058533138, arrivals 184/119. -/
theorem cell9_arrivals :
    iter 184 1058533138 = 1 ∧ iter 119 9526798241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058533138 ↔ P 9526798241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1058533138 ≠ iter k 9526798241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1794: u = 163 + 1794*2048 = 3674275, B = 2116382482, arrivals 215/223. -/
theorem cell10_arrivals :
    iter 215 2116382482 = 1 ∧ iter 223 19047442337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2116382482 ↔ P 19047442337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 222, value 2. -/
theorem cell10_meet : iter 222 2116382482 = iter 222 19047442337 := by
  decide +kernel
/-- Cell 11 at j = 1794: u = 1187 + 1794*4096 = 7349411, B = 4233260818, arrivals 224/148. -/
theorem cell11_arrivals :
    iter 224 4233260818 = 1 ∧ iter 148 38099347361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4233260818 ↔ P 38099347361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 223, value 2. -/
theorem cell11_meet : iter 223 4233260818 = iter 223 38099347361 := by
  decide +kernel
/-- Cell 12 at j = 1794: u = 7331 + 1794*8192 = 14703779, B = 8469376786, arrivals 122/187. -/
theorem cell12_arrivals :
    iter 122 8469376786 = 1 ∧ iter 187 76224391073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8469376786 ↔ P 76224391073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8469376786 ≠ iter k 76224391073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1794: u = 3235 + 1794*16384 = 29396131, B = 16932171538, arrivals 123/123. -/
theorem cell13_arrivals :
    iter 123 16932171538 = 1 ∧ iter 123 152389543841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16932171538 ↔ P 152389543841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 38. -/
theorem cell13_meet : iter 108 16932171538 = iter 108 152389543841 := by
  decide +kernel
/-- Cell 14 at j = 1794: u = 11427 + 1794*32768 = 58797219, B = 33867198226, arrivals 227/208. -/
theorem cell14_arrivals :
    iter 227 33867198226 = 1 ∧ iter 208 304804784033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33867198226 ↔ P 304804784033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33867198226 ≠ iter k 304804784033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1794: u = 27811 + 1794*131072 = 235170979, B = 135458483986, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 135458483986 = 1 ∧ iter 156 1219126355873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135458483986 ↔ P 1219126355873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 201132686. -/
theorem cell16_meet : iter 30 135458483986 = iter 30 1219126355873 := by
  decide +kernel
/-- Cell 17 at j = 1794: u = 224419 + 1794*262144 = 470510755, B = 271014194962, arrivals 154/184. -/
theorem cell17_arrivals :
    iter 154 271014194962 = 1 ∧ iter 184 2439127754657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271014194962 ↔ P 2439127754657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 271014194962 = iter 183 2439127754657 := by
  decide +kernel
/-- Cell 18 at j = 1794: u = 93347 + 1794*524288 = 940666019, B = 541823627026, arrivals 155/361. -/
theorem cell18_arrivals :
    iter 155 541823627026 = 1 ∧ iter 361 4876412643233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541823627026 ↔ P 4876412643233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 360, value 2. -/
theorem cell18_meet : iter 360 541823627026 = iter 360 4876412643233 := by
  decide +kernel
/-- Cell 28 at j = 1794: u = 409824419 + 1794*452984832 = 813064613027, B = 468325217103634, arrivals 247/296. -/
theorem cell28_arrivals :
    iter 247 468325217103634 = 1 ∧ iter 296 4214926953932705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468325217103634 ↔ P 4214926953932705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 468325217103634 ≠ iter k 4214926953932705 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1794: [3, 6, 8, 9, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16539922 ≠ iter k 148859297 ∧
    iter k 132325138 ≠ iter k 1190926241 ∧
    iter k 529313554 ≠ iter k 4763821985 ∧
    iter k 1058533138 ≠ iter k 9526798241 ∧
    iter k 8469376786 ≠ iter k 76224391073 ∧
    iter k 33867198226 ≠ iter k 304804784033 ∧
    iter k 468325217103634 ≠ iter k 4214926953932705 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1794
