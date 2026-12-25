set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2194.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2194, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2194 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2194.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2194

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










/-- Cell 0 at j = 2194: u = 0 + 2194*2 = 4388, B = 2527570, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2527570 = 1 ∧ iter 142 22748129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2527570 ↔ P 22748129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 480386. -/
theorem cell0_meet : iter 23 2527570 = iter 23 22748129 := by
  decide +kernel
/-- Cell 1 at j = 2194: u = 1 + 2194*4 = 8777, B = 5055634, arrivals 143/157. -/
theorem cell1_arrivals :
    iter 143 5055634 = 1 ∧ iter 157 45500705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5055634 ↔ P 45500705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 5055634 = iter 156 45500705 := by
  decide +kernel
/-- Cell 2 at j = 2194: u = 7 + 2194*8 = 17559, B = 10114066, arrivals 136/136. -/
theorem cell2_arrivals :
    iter 136 10114066 = 1 ∧ iter 136 91026593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10114066 ↔ P 91026593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 12845. -/
theorem cell2_meet : iter 54 10114066 = iter 54 91026593 := by
  decide +kernel
/-- Cell 3 at j = 2194: u = 11 + 2194*16 = 35115, B = 20226322, arrivals 183/107. -/
theorem cell3_arrivals :
    iter 183 20226322 = 1 ∧ iter 107 182036897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20226322 ↔ P 182036897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 20226322 = iter 182 182036897 := by
  decide +kernel
/-- Cell 4 at j = 2194: u = 19 + 2194*32 = 70227, B = 40450834, arrivals 146/184. -/
theorem cell4_arrivals :
    iter 146 40450834 = 1 ∧ iter 184 364057505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40450834 ↔ P 364057505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 40450834 = iter 183 364057505 := by
  decide +kernel
/-- Cell 5 at j = 2194: u = 3 + 2194*64 = 140419, B = 80881426, arrivals 120/250. -/
theorem cell5_arrivals :
    iter 120 80881426 = 1 ∧ iter 250 727932833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80881426 ↔ P 727932833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 249, value 2. -/
theorem cell5_meet : iter 249 80881426 = iter 249 727932833 := by
  decide +kernel
/-- Cell 6 at j = 2194: u = 99 + 2194*128 = 280931, B = 161816338, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 161816338 = 1 ∧ iter 129 1456347041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161816338 ↔ P 1456347041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 13151576. -/
theorem cell6_meet : iter 48 161816338 = iter 48 1456347041 := by
  decide +kernel
/-- Cell 7 at j = 2194: u = 35 + 2194*256 = 561699, B = 323538706, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 323538706 = 1 ∧ iter 160 2911848353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323538706 ↔ P 2911848353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 95, value 1955. -/
theorem cell7_meet : iter 95 323538706 = iter 95 2911848353 := by
  decide +kernel
/-- Cell 8 at j = 2194: u = 419 + 2194*512 = 1123747, B = 647278354, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 647278354 = 1 ∧ iter 142 5825505185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647278354 ↔ P 5825505185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 109351559. -/
theorem cell8_meet : iter 20 647278354 = iter 20 5825505185 := by
  decide +kernel
/-- Cell 9 at j = 2194: u = 675 + 2194*1024 = 2247331, B = 1294462738, arrivals 273/273. -/
theorem cell9_arrivals :
    iter 273 1294462738 = 1 ∧ iter 273 11650164641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1294462738 ↔ P 11650164641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 41003858. -/
theorem cell9_meet : iter 24 1294462738 = iter 24 11650164641 := by
  decide +kernel
/-- Cell 10 at j = 2194: u = 163 + 2194*2048 = 4493475, B = 2588241682, arrivals 152/182. -/
theorem cell10_arrivals :
    iter 152 2588241682 = 1 ∧ iter 182 23294175137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2588241682 ↔ P 23294175137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 2588241682 = iter 181 23294175137 := by
  decide +kernel
/-- Cell 11 at j = 2194: u = 1187 + 2194*4096 = 8987811, B = 5176979218, arrivals 115/164. -/
theorem cell11_arrivals :
    iter 115 5176979218 = 1 ∧ iter 164 46592812961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5176979218 ↔ P 46592812961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5176979218 ≠ iter k 46592812961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2194: u = 7331 + 2194*8192 = 17980579, B = 10356813586, arrivals 146/146. -/
theorem cell12_arrivals :
    iter 146 10356813586 = 1 ∧ iter 146 93211322273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10356813586 ↔ P 93211322273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 43791536. -/
theorem cell12_meet : iter 38 10356813586 = iter 38 93211322273 := by
  decide +kernel
/-- Cell 13 at j = 2194: u = 3235 + 2194*16384 = 35949731, B = 20707045138, arrivals 166/201. -/
theorem cell13_arrivals :
    iter 166 20707045138 = 1 ∧ iter 201 186363406241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20707045138 ↔ P 186363406241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20707045138 ≠ iter k 186363406241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2194: u = 11427 + 2194*32768 = 71904419, B = 41416945426, arrivals 167/129. -/
theorem cell14_arrivals :
    iter 167 41416945426 = 1 ∧ iter 129 372752508833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41416945426 ↔ P 372752508833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 41416945426 = iter 166 372752508833 := by
  decide +kernel
/-- Cell 16 at j = 2194: u = 27811 + 2194*131072 = 287599779, B = 165657472786, arrivals 169/261. -/
theorem cell16_arrivals :
    iter 169 165657472786 = 1 ∧ iter 261 1490917255073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165657472786 ↔ P 1490917255073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 260, value 2. -/
theorem cell16_meet : iter 260 165657472786 = iter 260 1490917255073 := by
  decide +kernel
/-- Cell 17 at j = 2194: u = 224419 + 2194*262144 = 575368355, B = 331412172562, arrivals 151/159. -/
theorem cell17_arrivals :
    iter 151 331412172562 = 1 ∧ iter 159 2982709553057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331412172562 ↔ P 2982709553057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 331412172562 = iter 158 2982709553057 := by
  decide +kernel
/-- Cell 18 at j = 2194: u = 93347 + 2194*524288 = 1150381219, B = 662619582226, arrivals 206/206. -/
theorem cell18_arrivals :
    iter 206 662619582226 = 1 ∧ iter 206 5963576240033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662619582226 ↔ P 5963576240033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 24960656. -/
theorem cell18_meet : iter 67 662619582226 = iter 67 5963576240033 := by
  decide +kernel
/-- Cell 28 at j = 2194: u = 409824419 + 2194*452984832 = 994258545827, B = 572692922396434, arrivals 165/165. -/
theorem cell28_arrivals :
    iter 165 572692922396434 = 1 ∧ iter 165 5154236301567905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572692922396434 ↔ P 5154236301567905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 75672109703. -/
theorem cell28_meet : iter 43 572692922396434 = iter 43 5154236301567905 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2194: [11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5176979218 ≠ iter k 46592812961 ∧
    iter k 20707045138 ≠ iter k 186363406241 :=
  ⟨cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2194
