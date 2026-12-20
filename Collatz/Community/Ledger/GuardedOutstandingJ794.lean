set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 794.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 794, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 794 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 794.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ794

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










/-- Cell 0 at j = 794: u = 0 + 794*2 = 1588, B = 914770, arrivals 131/93. -/
theorem cell0_arrivals :
    iter 131 914770 = 1 ∧ iter 93 8232929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914770 ↔ P 8232929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 914770 = iter 130 8232929 := by
  decide +kernel
/-- Cell 1 at j = 794: u = 1 + 794*4 = 3177, B = 1830034, arrivals 43/132. -/
theorem cell1_arrivals :
    iter 43 1830034 = 1 ∧ iter 132 16470305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1830034 ↔ P 16470305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1830034 ≠ iter k 16470305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 794: u = 7 + 794*8 = 6359, B = 3662866, arrivals 44/179. -/
theorem cell2_arrivals :
    iter 44 3662866 = 1 ∧ iter 179 32965793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3662866 ↔ P 32965793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3662866 ≠ iter k 32965793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 794: u = 11 + 794*16 = 12715, B = 7323922, arrivals 142/134. -/
theorem cell3_arrivals :
    iter 142 7323922 = 1 ∧ iter 134 65915297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7323922 ↔ P 65915297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 7323922 = iter 141 65915297 := by
  decide +kernel
/-- Cell 4 at j = 794: u = 19 + 794*32 = 25427, B = 14646034, arrivals 116/173. -/
theorem cell4_arrivals :
    iter 116 14646034 = 1 ∧ iter 173 131814305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14646034 ↔ P 131814305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14646034 ≠ iter k 131814305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 794: u = 3 + 794*64 = 50819, B = 29271826, arrivals 182/174. -/
theorem cell5_arrivals :
    iter 182 29271826 = 1 ∧ iter 174 263446433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29271826 ↔ P 263446433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 29271826 = iter 181 263446433 := by
  decide +kernel
/-- Cell 6 at j = 794: u = 99 + 794*128 = 101731, B = 58597138, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 58597138 = 1 ∧ iter 118 527374241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58597138 ↔ P 527374241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 21142640. -/
theorem cell6_meet : iter 30 58597138 = iter 30 527374241 := by
  decide +kernel
/-- Cell 7 at j = 794: u = 35 + 794*256 = 203299, B = 117100306, arrivals 138/184. -/
theorem cell7_arrivals :
    iter 138 117100306 = 1 ∧ iter 184 1053902753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117100306 ↔ P 1053902753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 183, value 2. -/
theorem cell7_meet : iter 183 117100306 = iter 183 1053902753 := by
  decide +kernel
/-- Cell 8 at j = 794: u = 419 + 794*512 = 406947, B = 234401554, arrivals 223/223. -/
theorem cell8_arrivals :
    iter 223 234401554 = 1 ∧ iter 223 2109613985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234401554 ↔ P 2109613985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 300711953. -/
theorem cell8_meet : iter 25 234401554 = iter 25 2109613985 := by
  decide +kernel
/-- Cell 9 at j = 794: u = 675 + 794*1024 = 813731, B = 468709138, arrivals 224/224. -/
theorem cell9_arrivals :
    iter 224 468709138 = 1 ∧ iter 224 4218382241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468709138 ↔ P 4218382241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 389. -/
theorem cell9_meet : iter 147 468709138 = iter 147 4218382241 := by
  decide +kernel
/-- Cell 10 at j = 794: u = 163 + 794*2048 = 1626275, B = 936734482, arrivals 106/168. -/
theorem cell10_arrivals :
    iter 106 936734482 = 1 ∧ iter 168 8430610337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936734482 ↔ P 8430610337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 936734482 = iter 167 8430610337 := by
  decide +kernel
/-- Cell 11 at j = 794: u = 1187 + 794*4096 = 3253411, B = 1873964818, arrivals 104/161. -/
theorem cell11_arrivals :
    iter 104 1873964818 = 1 ∧ iter 161 16865683361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1873964818 ↔ P 16865683361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1873964818 ≠ iter k 16865683361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 794: u = 7331 + 794*8192 = 6511779, B = 3750784786, arrivals 89/154. -/
theorem cell12_arrivals :
    iter 89 3750784786 = 1 ∧ iter 154 33757063073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3750784786 ↔ P 33757063073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3750784786 ≠ iter k 33757063073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 794: u = 3235 + 794*16384 = 13012131, B = 7494987538, arrivals 190/190. -/
theorem cell13_arrivals :
    iter 190 7494987538 = 1 ∧ iter 190 67454887841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7494987538 ↔ P 67454887841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 1880102. -/
theorem cell13_meet : iter 50 7494987538 = iter 50 67454887841 := by
  decide +kernel
/-- Cell 14 at j = 794: u = 11427 + 794*32768 = 26029219, B = 14992830226, arrivals 126/164. -/
theorem cell14_arrivals :
    iter 126 14992830226 = 1 ∧ iter 164 134935472033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14992830226 ↔ P 134935472033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 14992830226 = iter 163 134935472033 := by
  decide +kernel
/-- Cell 16 at j = 794: u = 27811 + 794*131072 = 104098979, B = 59961011986, arrivals 128/166. -/
theorem cell16_arrivals :
    iter 128 59961011986 = 1 ∧ iter 166 539649107873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59961011986 ↔ P 539649107873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 59961011986 = iter 165 539649107873 := by
  decide +kernel
/-- Cell 17 at j = 794: u = 224419 + 794*262144 = 208366755, B = 120019250962, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 120019250962 = 1 ∧ iter 159 1080173258657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120019250962 ↔ P 1080173258657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 1271558. -/
theorem cell17_meet : iter 72 120019250962 = iter 72 1080173258657 := by
  decide +kernel
/-- Cell 18 at j = 794: u = 93347 + 794*524288 = 416378019, B = 239833739026, arrivals 130/195. -/
theorem cell18_arrivals :
    iter 130 239833739026 = 1 ∧ iter 195 2158503651233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239833739026 ↔ P 2158503651233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 239833739026 ≠ iter k 2158503651233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 794: u = 409824419 + 794*452984832 = 360079781027, B = 207405953871634, arrivals 295/295. -/
theorem cell28_arrivals :
    iter 295 207405953871634 = 1 ∧ iter 295 1866653584844705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207405953871634 ↔ P 1866653584844705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 5562121709. -/
theorem cell28_meet : iter 77 207405953871634 = iter 77 1866653584844705 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 794: [1, 2, 4, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1830034 ≠ iter k 16470305 ∧
    iter k 3662866 ≠ iter k 32965793 ∧
    iter k 14646034 ≠ iter k 131814305 ∧
    iter k 1873964818 ≠ iter k 16865683361 ∧
    iter k 3750784786 ≠ iter k 33757063073 ∧
    iter k 239833739026 ≠ iter k 2158503651233 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ794
