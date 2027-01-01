set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3663.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3663, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3663 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3663.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3663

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










/-- Cell 0 at j = 3663: u = 0 + 3663*2 = 7326, B = 4219858, arrivals 176/87. -/
theorem cell0_arrivals :
    iter 176 4219858 = 1 ∧ iter 87 37978721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4219858 ↔ P 37978721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4219858 ≠ iter k 37978721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3663: u = 1 + 3663*4 = 14653, B = 8440210, arrivals 223/177. -/
theorem cell1_arrivals :
    iter 223 8440210 = 1 ∧ iter 177 75961889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8440210 ↔ P 75961889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 222, value 2. -/
theorem cell1_meet : iter 222 8440210 = iter 222 75961889 := by
  decide +kernel
/-- Cell 2 at j = 3663: u = 7 + 3663*8 = 29311, B = 16883218, arrivals 151/121. -/
theorem cell2_arrivals :
    iter 151 16883218 = 1 ∧ iter 121 151948961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16883218 ↔ P 151948961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16883218 = iter 150 151948961 := by
  decide +kernel
/-- Cell 3 at j = 3663: u = 11 + 3663*16 = 58619, B = 33764626, arrivals 90/106. -/
theorem cell3_arrivals :
    iter 90 33764626 = 1 ∧ iter 106 303881633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33764626 ↔ P 303881633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 33764626 = iter 105 303881633 := by
  decide +kernel
/-- Cell 4 at j = 3663: u = 19 + 3663*32 = 117235, B = 67527442, arrivals 123/188. -/
theorem cell4_arrivals :
    iter 123 67527442 = 1 ∧ iter 188 607746977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67527442 ↔ P 607746977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67527442 ≠ iter k 607746977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3663: u = 3 + 3663*64 = 234435, B = 135034642, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 135034642 = 1 ∧ iter 143 1215311777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135034642 ↔ P 1215311777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 1371863. -/
theorem cell5_meet : iter 51 135034642 = iter 51 1215311777 := by
  decide +kernel
/-- Cell 6 at j = 3663: u = 99 + 3663*128 = 468963, B = 270122770, arrivals 147/93. -/
theorem cell6_arrivals :
    iter 147 270122770 = 1 ∧ iter 93 2431104929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270122770 ↔ P 2431104929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 270122770 = iter 146 2431104929 := by
  decide +kernel
/-- Cell 7 at j = 3663: u = 35 + 3663*256 = 937763, B = 540151570, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 540151570 = 1 ∧ iter 210 4861364129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540151570 ↔ P 4861364129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 121671335. -/
theorem cell7_meet : iter 18 540151570 = iter 18 4861364129 := by
  decide +kernel
/-- Cell 8 at j = 3663: u = 419 + 3663*512 = 1875875, B = 1080504082, arrivals 230/146. -/
theorem cell8_arrivals :
    iter 230 1080504082 = 1 ∧ iter 146 9724536737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080504082 ↔ P 9724536737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 229, value 2. -/
theorem cell8_meet : iter 229 1080504082 = iter 229 9724536737 := by
  decide +kernel
/-- Cell 9 at j = 3663: u = 675 + 3663*1024 = 3751587, B = 2160914194, arrivals 96/150. -/
theorem cell9_arrivals :
    iter 96 2160914194 = 1 ∧ iter 150 19448227745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2160914194 ↔ P 19448227745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 2160914194 = iter 149 19448227745 := by
  decide +kernel
/-- Cell 10 at j = 3663: u = 163 + 3663*2048 = 7501987, B = 4321144594, arrivals 121/129. -/
theorem cell10_arrivals :
    iter 121 4321144594 = 1 ∧ iter 129 38890301345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4321144594 ↔ P 38890301345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4321144594 = iter 128 38890301345 := by
  decide +kernel
/-- Cell 11 at j = 3663: u = 1187 + 3663*4096 = 15004835, B = 8642785042, arrivals 130/149. -/
theorem cell11_arrivals :
    iter 130 8642785042 = 1 ∧ iter 149 77785065377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8642785042 ↔ P 77785065377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8642785042 ≠ iter k 77785065377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3663: u = 7331 + 3663*8192 = 30014627, B = 17288425234, arrivals 150/169. -/
theorem cell12_arrivals :
    iter 150 17288425234 = 1 ∧ iter 169 155595827105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17288425234 ↔ P 155595827105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17288425234 ≠ iter k 155595827105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3663: u = 3235 + 3663*16384 = 60017827, B = 34570268434, arrivals 124/170. -/
theorem cell13_arrivals :
    iter 124 34570268434 = 1 ∧ iter 170 311132415905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34570268434 ↔ P 311132415905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 34570268434 = iter 169 311132415905 := by
  decide +kernel
/-- Cell 14 at j = 3663: u = 11427 + 3663*32768 = 120040611, B = 69143392018, arrivals 144/209. -/
theorem cell14_arrivals :
    iter 144 69143392018 = 1 ∧ iter 209 622290528161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69143392018 ↔ P 622290528161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69143392018 ≠ iter k 622290528161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3663: u = 27811 + 3663*131072 = 480144547, B = 276563259154, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 276563259154 = 1 ∧ iter 211 2489069332385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276563259154 ↔ P 2489069332385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 153993431. -/
theorem cell16_meet : iter 33 276563259154 = iter 33 2489069332385 := by
  decide +kernel
/-- Cell 17 at j = 3663: u = 224419 + 3663*262144 = 960457891, B = 553223745298, arrivals 155/158. -/
theorem cell17_arrivals :
    iter 155 553223745298 = 1 ∧ iter 158 4979013707681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553223745298 ↔ P 4979013707681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 553223745298 ≠ iter k 4979013707681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3663: u = 93347 + 3663*524288 = 1920560291, B = 1106242727698, arrivals 156/129. -/
theorem cell18_arrivals :
    iter 156 1106242727698 = 1 ∧ iter 129 9956184549281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106242727698 ↔ P 9956184549281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1106242727698 ≠ iter k 9956184549281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3663: u = 409824419 + 3663*452984832 = 1659693264035, B = 955983320084242, arrivals 161/278. -/
theorem cell28_arrivals :
    iter 161 955983320084242 = 1 ∧ iter 278 8603849880758177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955983320084242 ↔ P 8603849880758177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 955983320084242 ≠ iter k 8603849880758177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3663: [0, 4, 11, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4219858 ≠ iter k 37978721 ∧
    iter k 67527442 ≠ iter k 607746977 ∧
    iter k 8642785042 ≠ iter k 77785065377 ∧
    iter k 17288425234 ≠ iter k 155595827105 ∧
    iter k 69143392018 ≠ iter k 622290528161 ∧
    iter k 553223745298 ≠ iter k 4979013707681 ∧
    iter k 1106242727698 ≠ iter k 9956184549281 ∧
    iter k 955983320084242 ≠ iter k 8603849880758177 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3663
