set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1802.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1802, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1802 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1802.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1802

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










/-- Cell 0 at j = 1802: u = 0 + 1802*2 = 3604, B = 2075986, arrivals 110/148. -/
theorem cell0_arrivals :
    iter 110 2075986 = 1 ∧ iter 148 18683873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2075986 ↔ P 18683873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2075986 = iter 147 18683873 := by
  decide +kernel
/-- Cell 1 at j = 1802: u = 1 + 1802*4 = 7209, B = 4152466, arrivals 130/130. -/
theorem cell1_arrivals :
    iter 130 4152466 = 1 ∧ iter 130 37372193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4152466 ↔ P 37372193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 20. -/
theorem cell1_meet : iter 124 4152466 = iter 124 37372193 := by
  decide +kernel
/-- Cell 2 at j = 1802: u = 7 + 1802*8 = 14423, B = 8307730, arrivals 131/107. -/
theorem cell2_arrivals :
    iter 131 8307730 = 1 ∧ iter 107 74769569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8307730 ↔ P 74769569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 8307730 = iter 130 74769569 := by
  decide +kernel
/-- Cell 3 at j = 1802: u = 11 + 1802*16 = 28843, B = 16613650, arrivals 124/170. -/
theorem cell3_arrivals :
    iter 124 16613650 = 1 ∧ iter 170 149522849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16613650 ↔ P 149522849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 169, value 2. -/
theorem cell3_meet : iter 169 16613650 = iter 169 149522849 := by
  decide +kernel
/-- Cell 4 at j = 1802: u = 19 + 1802*32 = 57683, B = 33225490, arrivals 114/193. -/
theorem cell4_arrivals :
    iter 114 33225490 = 1 ∧ iter 193 299029409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33225490 ↔ P 299029409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33225490 ≠ iter k 299029409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1802: u = 3 + 1802*64 = 115331, B = 66430738, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 66430738 = 1 ∧ iter 110 597876641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66430738 ↔ P 597876641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 5708. -/
theorem cell5_meet : iter 88 66430738 = iter 88 597876641 := by
  decide +kernel
/-- Cell 6 at j = 1802: u = 99 + 1802*128 = 230755, B = 132914962, arrivals 135/111. -/
theorem cell6_arrivals :
    iter 135 132914962 = 1 ∧ iter 111 1196234657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132914962 ↔ P 1196234657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 132914962 = iter 134 1196234657 := by
  decide +kernel
/-- Cell 7 at j = 1802: u = 35 + 1802*256 = 461347, B = 265735954, arrivals 136/155. -/
theorem cell7_arrivals :
    iter 136 265735954 = 1 ∧ iter 155 2391623585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265735954 ↔ P 2391623585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 265735954 ≠ iter k 2391623585 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1802: u = 419 + 1802*512 = 923043, B = 531672850, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 531672850 = 1 ∧ iter 156 4785055649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531672850 ↔ P 4785055649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 8992253. -/
theorem cell8_meet : iter 36 531672850 = iter 36 4785055649 := by
  decide +kernel
/-- Cell 9 at j = 1802: u = 675 + 1802*1024 = 1845923, B = 1063251730, arrivals 165/130. -/
theorem cell9_arrivals :
    iter 165 1063251730 = 1 ∧ iter 130 9569265569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063251730 ↔ P 9569265569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1063251730 ≠ iter k 9569265569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1802: u = 163 + 1802*2048 = 3690659, B = 2125819666, arrivals 115/158. -/
theorem cell10_arrivals :
    iter 115 2125819666 = 1 ∧ iter 158 19132376993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2125819666 ↔ P 19132376993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2125819666 ≠ iter k 19132376993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1802: u = 1187 + 1802*4096 = 7382179, B = 4252135186, arrivals 178/159. -/
theorem cell11_arrivals :
    iter 178 4252135186 = 1 ∧ iter 159 38269216673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4252135186 ↔ P 38269216673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4252135186 ≠ iter k 38269216673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1802: u = 7331 + 1802*8192 = 14769315, B = 8507125522, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 8507125522 = 1 ∧ iter 117 76564129697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8507125522 ↔ P 76564129697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 84, value 5348. -/
theorem cell12_meet : iter 84 8507125522 = iter 84 76564129697 := by
  decide +kernel
/-- Cell 13 at j = 1802: u = 3235 + 1802*16384 = 29527203, B = 17007669010, arrivals 142/188. -/
theorem cell13_arrivals :
    iter 142 17007669010 = 1 ∧ iter 188 153069021089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17007669010 ↔ P 153069021089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 17007669010 = iter 187 153069021089 := by
  decide +kernel
/-- Cell 14 at j = 1802: u = 11427 + 1802*32768 = 59059363, B = 34018193170, arrivals 181/143. -/
theorem cell14_arrivals :
    iter 181 34018193170 = 1 ∧ iter 143 306163738529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34018193170 ↔ P 306163738529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 34018193170 = iter 180 306163738529 := by
  decide +kernel
/-- Cell 16 at j = 1802: u = 27811 + 1802*131072 = 236219555, B = 136062463762, arrivals 121/153. -/
theorem cell16_arrivals :
    iter 121 136062463762 = 1 ∧ iter 153 1224562173857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136062463762 ↔ P 1224562173857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 152, value 2. -/
theorem cell16_meet : iter 152 136062463762 = iter 152 1224562173857 := by
  decide +kernel
/-- Cell 17 at j = 1802: u = 224419 + 1802*262144 = 472607907, B = 272222154514, arrivals 165/230. -/
theorem cell17_arrivals :
    iter 165 272222154514 = 1 ∧ iter 230 2449999390625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272222154514 ↔ P 2449999390625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 272222154514 ≠ iter k 2449999390625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1802: u = 93347 + 1802*524288 = 944860323, B = 544239546130, arrivals 193/196. -/
theorem cell18_arrivals :
    iter 193 544239546130 = 1 ∧ iter 196 4898155915169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544239546130 ↔ P 4898155915169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 544239546130 ≠ iter k 4898155915169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1802: u = 409824419 + 1802*452984832 = 816688491683, B = 470412571209490, arrivals 244/198. -/
theorem cell28_arrivals :
    iter 244 470412571209490 = 1 ∧ iter 198 4233713140885409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470412571209490 ↔ P 4233713140885409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 470412571209490 = iter 243 4233713140885409 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1802: [4, 7, 9, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33225490 ≠ iter k 299029409 ∧
    iter k 265735954 ≠ iter k 2391623585 ∧
    iter k 1063251730 ≠ iter k 9569265569 ∧
    iter k 2125819666 ≠ iter k 19132376993 ∧
    iter k 4252135186 ≠ iter k 38269216673 ∧
    iter k 272222154514 ≠ iter k 2449999390625 ∧
    iter k 544239546130 ≠ iter k 4898155915169 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1802
