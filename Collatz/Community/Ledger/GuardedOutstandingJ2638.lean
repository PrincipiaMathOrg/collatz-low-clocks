set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2638.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2638, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2638 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2638.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2638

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










/-- Cell 0 at j = 2638: u = 0 + 2638*2 = 5276, B = 3039058, arrivals 231/120. -/
theorem cell0_arrivals :
    iter 231 3039058 = 1 ∧ iter 120 27351521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3039058 ↔ P 27351521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3039058 ≠ iter k 27351521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2638: u = 1 + 2638*4 = 10553, B = 6078610, arrivals 129/75. -/
theorem cell1_arrivals :
    iter 129 6078610 = 1 ∧ iter 75 54707489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6078610 ↔ P 54707489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6078610 = iter 128 54707489 := by
  decide +kernel
/-- Cell 2 at j = 2638: u = 7 + 2638*8 = 21111, B = 12160018, arrivals 111/168. -/
theorem cell2_arrivals :
    iter 111 12160018 = 1 ∧ iter 168 109440161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12160018 ↔ P 109440161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12160018 ≠ iter k 109440161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2638: u = 11 + 2638*16 = 42219, B = 24318226, arrivals 161/169. -/
theorem cell3_arrivals :
    iter 161 24318226 = 1 ∧ iter 169 218864033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24318226 ↔ P 218864033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24318226 = iter 168 218864033 := by
  decide +kernel
/-- Cell 4 at j = 2638: u = 19 + 2638*32 = 84435, B = 48634642, arrivals 62/170. -/
theorem cell4_arrivals :
    iter 62 48634642 = 1 ∧ iter 170 437711777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48634642 ↔ P 437711777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 48634642 = iter 169 437711777 := by
  decide +kernel
/-- Cell 5 at j = 2638: u = 3 + 2638*64 = 168835, B = 97249042, arrivals 98/179. -/
theorem cell5_arrivals :
    iter 98 97249042 = 1 ∧ iter 179 875241377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97249042 ↔ P 875241377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97249042 ≠ iter k 875241377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2638: u = 99 + 2638*128 = 337763, B = 194551570, arrivals 99/134. -/
theorem cell6_arrivals :
    iter 99 194551570 = 1 ∧ iter 134 1750964129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194551570 ↔ P 1750964129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194551570 ≠ iter k 1750964129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2638: u = 35 + 2638*256 = 675363, B = 389009170, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 389009170 = 1 ∧ iter 127 3501082529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389009170 ↔ P 3501082529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 5476619. -/
theorem cell7_meet : iter 22 389009170 = iter 22 3501082529 := by
  decide +kernel
/-- Cell 8 at j = 2638: u = 419 + 2638*512 = 1351075, B = 778219282, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 778219282 = 1 ∧ iter 166 7003973537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778219282 ↔ P 7003973537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 87648527. -/
theorem cell8_meet : iter 19 778219282 = iter 19 7003973537 := by
  decide +kernel
/-- Cell 9 at j = 2638: u = 675 + 2638*1024 = 2701987, B = 1556344594, arrivals 175/156. -/
theorem cell9_arrivals :
    iter 175 1556344594 = 1 ∧ iter 156 14007101345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1556344594 ↔ P 14007101345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1556344594 ≠ iter k 14007101345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2638: u = 163 + 2638*2048 = 5402787, B = 3112005394, arrivals 119/138. -/
theorem cell10_arrivals :
    iter 119 3112005394 = 1 ∧ iter 138 28008048545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3112005394 ↔ P 28008048545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3112005394 ≠ iter k 28008048545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2638: u = 1187 + 2638*4096 = 10806435, B = 6224506642, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6224506642 = 1 ∧ iter 139 56020559777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6224506642 ↔ P 56020559777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 11. -/
theorem cell11_meet : iter 129 6224506642 = iter 129 56020559777 := by
  decide +kernel
/-- Cell 12 at j = 2638: u = 7331 + 2638*8192 = 21617827, B = 12451868434, arrivals 121/170. -/
theorem cell12_arrivals :
    iter 121 12451868434 = 1 ∧ iter 170 112066815905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12451868434 ↔ P 112066815905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12451868434 ≠ iter k 112066815905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2638: u = 3235 + 2638*16384 = 43224227, B = 24897154834, arrivals 106/187. -/
theorem cell13_arrivals :
    iter 106 24897154834 = 1 ∧ iter 187 224074393505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24897154834 ↔ P 224074393505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24897154834 ≠ iter k 224074393505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2638: u = 11427 + 2638*32768 = 86453411, B = 49797164818, arrivals 104/161. -/
theorem cell14_arrivals :
    iter 104 49797164818 = 1 ∧ iter 161 448174483361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49797164818 ↔ P 448174483361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49797164818 ≠ iter k 448174483361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2638: u = 27811 + 2638*131072 = 345795747, B = 199178350354, arrivals 247/182. -/
theorem cell16_arrivals :
    iter 247 199178350354 = 1 ∧ iter 182 1792605153185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199178350354 ↔ P 1792605153185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 199178350354 ≠ iter k 1792605153185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2638: u = 224419 + 2638*262144 = 691760291, B = 398453927698, arrivals 126/159. -/
theorem cell17_arrivals :
    iter 126 398453927698 = 1 ∧ iter 159 3586085349281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398453927698 ↔ P 3586085349281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 398453927698 ≠ iter k 3586085349281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2638: u = 93347 + 2638*524288 = 1383165091, B = 796703092498, arrivals 211/176. -/
theorem cell18_arrivals :
    iter 211 796703092498 = 1 ∧ iter 176 7170327832481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796703092498 ↔ P 7170327832481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 796703092498 ≠ iter k 7170327832481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2638: u = 409824419 + 2638*452984832 = 1195383811235, B = 688541075271442, arrivals 219/197. -/
theorem cell28_arrivals :
    iter 219 688541075271442 = 1 ∧ iter 197 6196869677442977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688541075271442 ↔ P 6196869677442977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 2. -/
theorem cell28_meet : iter 218 688541075271442 = iter 218 6196869677442977 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 2638: [0, 2, 5, 6, 9, 10, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3039058 ≠ iter k 27351521 ∧
    iter k 12160018 ≠ iter k 109440161 ∧
    iter k 97249042 ≠ iter k 875241377 ∧
    iter k 194551570 ≠ iter k 1750964129 ∧
    iter k 1556344594 ≠ iter k 14007101345 ∧
    iter k 3112005394 ≠ iter k 28008048545 ∧
    iter k 12451868434 ≠ iter k 112066815905 ∧
    iter k 24897154834 ≠ iter k 224074393505 ∧
    iter k 49797164818 ≠ iter k 448174483361 ∧
    iter k 199178350354 ≠ iter k 1792605153185 ∧
    iter k 398453927698 ≠ iter k 3586085349281 ∧
    iter k 796703092498 ≠ iter k 7170327832481 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2638
