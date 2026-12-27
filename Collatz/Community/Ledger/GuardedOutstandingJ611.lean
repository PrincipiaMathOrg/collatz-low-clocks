set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 611.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 611, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 611 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 611.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ611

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










/-- Cell 0 at j = 611: u = 0 + 611*2 = 1222, B = 703954, arrivals 72/102. -/
theorem cell0_arrivals :
    iter 72 703954 = 1 ∧ iter 102 6335585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703954 ↔ P 6335585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 703954 = iter 101 6335585 := by
  decide +kernel
/-- Cell 1 at j = 611: u = 1 + 611*4 = 2445, B = 1408402, arrivals 57/57. -/
theorem cell1_arrivals :
    iter 57 1408402 = 1 ∧ iter 57 12675617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1408402 ↔ P 12675617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 12548. -/
theorem cell1_meet : iter 29 1408402 = iter 29 12675617 := by
  decide +kernel
/-- Cell 2 at j = 611: u = 7 + 611*8 = 4895, B = 2819602, arrivals 55/131. -/
theorem cell2_arrivals :
    iter 55 2819602 = 1 ∧ iter 131 25376417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2819602 ↔ P 25376417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 2819602 = iter 130 25376417 := by
  decide +kernel
/-- Cell 3 at j = 611: u = 11 + 611*16 = 9787, B = 5637394, arrivals 121/159. -/
theorem cell3_arrivals :
    iter 121 5637394 = 1 ∧ iter 159 50736545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5637394 ↔ P 50736545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 5637394 = iter 158 50736545 := by
  decide +kernel
/-- Cell 4 at j = 611: u = 19 + 611*32 = 19571, B = 11272978, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 11272978 = 1 ∧ iter 106 101456801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11272978 ↔ P 101456801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 77, value 911. -/
theorem cell4_meet : iter 77 11272978 = iter 77 101456801 := by
  decide +kernel
/-- Cell 5 at j = 611: u = 3 + 611*64 = 39107, B = 22525714, arrivals 123/161. -/
theorem cell5_arrivals :
    iter 123 22525714 = 1 ∧ iter 161 202731425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22525714 ↔ P 202731425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 22525714 = iter 160 202731425 := by
  decide +kernel
/-- Cell 6 at j = 611: u = 99 + 611*128 = 78307, B = 45104914, arrivals 181/200. -/
theorem cell6_arrivals :
    iter 181 45104914 = 1 ∧ iter 200 405944225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45104914 ↔ P 405944225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 45104914 ≠ iter k 405944225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 611: u = 35 + 611*256 = 156451, B = 90115858, arrivals 155/109. -/
theorem cell7_arrivals :
    iter 155 90115858 = 1 ∧ iter 109 811042721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90115858 ↔ P 811042721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 154, value 2. -/
theorem cell7_meet : iter 154 90115858 = iter 154 811042721 := by
  decide +kernel
/-- Cell 8 at j = 611: u = 419 + 611*512 = 313251, B = 180432658, arrivals 80/156. -/
theorem cell8_arrivals :
    iter 80 180432658 = 1 ∧ iter 156 1623893921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180432658 ↔ P 1623893921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 180432658 = iter 155 1623893921 := by
  decide +kernel
/-- Cell 9 at j = 611: u = 675 + 611*1024 = 626339, B = 360771346, arrivals 127/111. -/
theorem cell9_arrivals :
    iter 127 360771346 = 1 ∧ iter 111 3246942113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360771346 ↔ P 3246942113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 360771346 = iter 126 3246942113 := by
  decide +kernel
/-- Cell 10 at j = 611: u = 163 + 611*2048 = 1251491, B = 720858898, arrivals 185/185. -/
theorem cell10_arrivals :
    iter 185 720858898 = 1 ∧ iter 185 6487730081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720858898 ↔ P 6487730081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 34, value 5418659. -/
theorem cell10_meet : iter 34 720858898 = iter 34 6487730081 := by
  decide +kernel
/-- Cell 11 at j = 611: u = 1187 + 611*4096 = 2503843, B = 1442213650, arrivals 113/194. -/
theorem cell11_arrivals :
    iter 113 1442213650 = 1 ∧ iter 194 12979922849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1442213650 ↔ P 12979922849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1442213650 ≠ iter k 12979922849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 611: u = 7331 + 611*8192 = 5012643, B = 2887282450, arrivals 160/130. -/
theorem cell12_arrivals :
    iter 160 2887282450 = 1 ∧ iter 130 25985542049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2887282450 ↔ P 25985542049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 2887282450 = iter 159 25985542049 := by
  decide +kernel
/-- Cell 13 at j = 611: u = 3235 + 611*16384 = 10013859, B = 5767982866, arrivals 196/161. -/
theorem cell13_arrivals :
    iter 196 5767982866 = 1 ∧ iter 161 51911845793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5767982866 ↔ P 51911845793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5767982866 ≠ iter k 51911845793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 611: u = 11427 + 611*32768 = 20032675, B = 11538820882, arrivals 170/170. -/
theorem cell14_arrivals :
    iter 170 11538820882 = 1 ∧ iter 170 103849387937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11538820882 ↔ P 103849387937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 38. -/
theorem cell14_meet : iter 155 11538820882 = iter 155 103849387937 := by
  decide +kernel
/-- Cell 16 at j = 611: u = 27811 + 611*131072 = 80112803, B = 46144974610, arrivals 102/102. -/
theorem cell16_arrivals :
    iter 102 46144974610 = 1 ∧ iter 102 415304771489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46144974610 ↔ P 415304771489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 137034794. -/
theorem cell16_meet : iter 29 46144974610 = iter 29 415304771489 := by
  decide +kernel
/-- Cell 17 at j = 611: u = 224419 + 611*262144 = 160394403, B = 92387176210, arrivals 154/184. -/
theorem cell17_arrivals :
    iter 154 92387176210 = 1 ∧ iter 184 831484585889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92387176210 ↔ P 831484585889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 92387176210 = iter 183 831484585889 := by
  decide +kernel
/-- Cell 18 at j = 611: u = 93347 + 611*524288 = 320433315, B = 184569589522, arrivals 120/231. -/
theorem cell18_arrivals :
    iter 120 184569589522 = 1 ∧ iter 231 1661126305697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184569589522 ↔ P 1661126305697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 184569589522 ≠ iter k 1661126305697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 611: u = 409824419 + 611*452984832 = 277183556771, B = 159657728700178, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 159657728700178 = 1 ∧ iter 236 1436919558301601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159657728700178 ↔ P 1436919558301601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 2503112069. -/
theorem cell28_meet : iter 54 159657728700178 = iter 54 1436919558301601 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 611: [6, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 45104914 ≠ iter k 405944225 ∧
    iter k 1442213650 ≠ iter k 12979922849 ∧
    iter k 5767982866 ≠ iter k 51911845793 ∧
    iter k 184569589522 ≠ iter k 1661126305697 :=
  ⟨cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ611
