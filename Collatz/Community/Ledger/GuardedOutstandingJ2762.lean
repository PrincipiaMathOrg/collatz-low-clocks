set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2762.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2762, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2762 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2762.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2762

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










/-- Cell 0 at j = 2762: u = 0 + 2762*2 = 5524, B = 3181906, arrivals 71/74. -/
theorem cell0_arrivals :
    iter 71 3181906 = 1 ∧ iter 74 28637153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3181906 ↔ P 28637153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3181906 ≠ iter k 28637153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2762: u = 1 + 2762*4 = 11049, B = 6364306, arrivals 148/75. -/
theorem cell1_arrivals :
    iter 148 6364306 = 1 ∧ iter 75 57278753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6364306 ↔ P 57278753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6364306 ≠ iter k 57278753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2762: u = 7 + 2762*8 = 22103, B = 12731410, arrivals 54/111. -/
theorem cell2_arrivals :
    iter 54 12731410 = 1 ∧ iter 111 114582689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12731410 ↔ P 114582689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12731410 ≠ iter k 114582689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2762: u = 11 + 2762*16 = 44203, B = 25461010, arrivals 139/158. -/
theorem cell3_arrivals :
    iter 139 25461010 = 1 ∧ iter 158 229149089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25461010 ↔ P 229149089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25461010 ≠ iter k 229149089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2762: u = 19 + 2762*32 = 88403, B = 50920210, arrivals 75/216. -/
theorem cell4_arrivals :
    iter 75 50920210 = 1 ∧ iter 216 458281889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50920210 ↔ P 458281889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50920210 ≠ iter k 458281889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2762: u = 3 + 2762*64 = 176771, B = 101820178, arrivals 152/160. -/
theorem cell5_arrivals :
    iter 152 101820178 = 1 ∧ iter 160 916381601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101820178 ↔ P 916381601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 101820178 = iter 159 916381601 := by
  decide +kernel
/-- Cell 6 at j = 2762: u = 99 + 2762*128 = 353635, B = 203693842, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 203693842 = 1 ∧ iter 115 1833244577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203693842 ↔ P 1833244577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 6890204. -/
theorem cell6_meet : iter 35 203693842 = iter 35 1833244577 := by
  decide +kernel
/-- Cell 7 at j = 2762: u = 35 + 2762*256 = 707107, B = 407293714, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 407293714 = 1 ∧ iter 116 3665643425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407293714 ↔ P 3665643425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 46, value 60545. -/
theorem cell7_meet : iter 46 407293714 = iter 46 3665643425 := by
  decide +kernel
/-- Cell 8 at j = 2762: u = 419 + 2762*512 = 1414563, B = 814788370, arrivals 109/136. -/
theorem cell8_arrivals :
    iter 109 814788370 = 1 ∧ iter 136 7333095329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814788370 ↔ P 7333095329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 814788370 ≠ iter k 7333095329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2762: u = 675 + 2762*1024 = 2828963, B = 1629482770, arrivals 164/145. -/
theorem cell9_arrivals :
    iter 164 1629482770 = 1 ∧ iter 145 14665344929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1629482770 ↔ P 14665344929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1629482770 ≠ iter k 14665344929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2762: u = 163 + 2762*2048 = 5656739, B = 3258281746, arrivals 157/222. -/
theorem cell10_arrivals :
    iter 157 3258281746 = 1 ∧ iter 222 29324535713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3258281746 ↔ P 29324535713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3258281746 ≠ iter k 29324535713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2762: u = 1187 + 2762*4096 = 11314339, B = 6517059346, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 6517059346 = 1 ∧ iter 120 58653534113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6517059346 ↔ P 58653534113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 821. -/
theorem cell11_meet : iter 99 6517059346 = iter 99 58653534113 := by
  decide +kernel
/-- Cell 12 at j = 2762: u = 7331 + 2762*8192 = 22633635, B = 13036973842, arrivals 83/205. -/
theorem cell12_arrivals :
    iter 83 13036973842 = 1 ∧ iter 205 117332764577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13036973842 ↔ P 117332764577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 13036973842 = iter 204 117332764577 := by
  decide +kernel
/-- Cell 13 at j = 2762: u = 3235 + 2762*16384 = 45255843, B = 26067365650, arrivals 122/225. -/
theorem cell13_arrivals :
    iter 122 26067365650 = 1 ∧ iter 225 234606290849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26067365650 ↔ P 234606290849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26067365650 ≠ iter k 234606290849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2762: u = 11427 + 2762*32768 = 90516643, B = 52137586450, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 52137586450 = 1 ∧ iter 123 469238278049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52137586450 ↔ P 469238278049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 552377. -/
theorem cell14_meet : iter 72 52137586450 = iter 72 469238278049 := by
  decide +kernel
/-- Cell 16 at j = 2762: u = 27811 + 2762*131072 = 362048675, B = 208540036882, arrivals 152/255. -/
theorem cell16_arrivals :
    iter 152 208540036882 = 1 ∧ iter 255 1876860331937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208540036882 ↔ P 1876860331937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 208540036882 ≠ iter k 1876860331937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2762: u = 224419 + 2762*262144 = 724266147, B = 417177300754, arrivals 91/172. -/
theorem cell17_arrivals :
    iter 91 417177300754 = 1 ∧ iter 172 3754595706785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417177300754 ↔ P 3754595706785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 417177300754 ≠ iter k 3754595706785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2762: u = 93347 + 2762*524288 = 1448176803, B = 834149838610, arrivals 127/154. -/
theorem cell18_arrivals :
    iter 127 834149838610 = 1 ∧ iter 154 7507348547489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834149838610 ↔ P 7507348547489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 834149838610 ≠ iter k 7507348547489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2762: u = 409824419 + 2762*452984832 = 1251553930403, B = 720895063912210, arrivals 143/178. -/
theorem cell28_arrivals :
    iter 143 720895063912210 = 1 ∧ iter 178 6488055575209889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720895063912210 ↔ P 6488055575209889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 720895063912210 ≠ iter k 6488055575209889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 2762: [0, 1, 2, 3, 4, 8, 9, 10, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3181906 ≠ iter k 28637153 ∧
    iter k 6364306 ≠ iter k 57278753 ∧
    iter k 12731410 ≠ iter k 114582689 ∧
    iter k 25461010 ≠ iter k 229149089 ∧
    iter k 50920210 ≠ iter k 458281889 ∧
    iter k 814788370 ≠ iter k 7333095329 ∧
    iter k 1629482770 ≠ iter k 14665344929 ∧
    iter k 3258281746 ≠ iter k 29324535713 ∧
    iter k 26067365650 ≠ iter k 234606290849 ∧
    iter k 208540036882 ≠ iter k 1876860331937 ∧
    iter k 417177300754 ≠ iter k 3754595706785 ∧
    iter k 834149838610 ≠ iter k 7507348547489 ∧
    iter k 720895063912210 ≠ iter k 6488055575209889 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2762
