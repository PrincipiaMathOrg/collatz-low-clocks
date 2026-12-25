set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1370.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1370, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1370 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1370.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1370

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










/-- Cell 0 at j = 1370: u = 0 + 1370*2 = 2740, B = 1578322, arrivals 192/84. -/
theorem cell0_arrivals :
    iter 192 1578322 = 1 ∧ iter 84 14204897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1578322 ↔ P 14204897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 1578322 = iter 191 14204897 := by
  decide +kernel
/-- Cell 1 at j = 1370: u = 1 + 1370*4 = 5481, B = 3157138, arrivals 85/147. -/
theorem cell1_arrivals :
    iter 85 3157138 = 1 ∧ iter 147 28414241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3157138 ↔ P 28414241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 3157138 = iter 146 28414241 := by
  decide +kernel
/-- Cell 2 at j = 1370: u = 7 + 1370*8 = 10967, B = 6317074, arrivals 72/137. -/
theorem cell2_arrivals :
    iter 72 6317074 = 1 ∧ iter 137 56853665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6317074 ↔ P 56853665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6317074 ≠ iter k 56853665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1370: u = 11 + 1370*16 = 21931, B = 12632338, arrivals 157/119. -/
theorem cell3_arrivals :
    iter 157 12632338 = 1 ∧ iter 119 113691041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12632338 ↔ P 113691041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 12632338 = iter 156 113691041 := by
  decide +kernel
/-- Cell 4 at j = 1370: u = 19 + 1370*32 = 43859, B = 25262866, arrivals 88/123. -/
theorem cell4_arrivals :
    iter 88 25262866 = 1 ∧ iter 123 227365793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25262866 ↔ P 227365793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25262866 ≠ iter k 227365793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1370: u = 3 + 1370*64 = 87683, B = 50505490, arrivals 132/159. -/
theorem cell5_arrivals :
    iter 132 50505490 = 1 ∧ iter 159 454549409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50505490 ↔ P 454549409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50505490 ≠ iter k 454549409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1370: u = 99 + 1370*128 = 175459, B = 101064466, arrivals 90/125. -/
theorem cell6_arrivals :
    iter 90 101064466 = 1 ∧ iter 125 909580193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101064466 ↔ P 909580193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 101064466 ≠ iter k 909580193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1370: u = 35 + 1370*256 = 350755, B = 202034962, arrivals 199/115. -/
theorem cell7_arrivals :
    iter 199 202034962 = 1 ∧ iter 115 1818314657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202034962 ↔ P 1818314657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 198, value 2. -/
theorem cell7_meet : iter 198 202034962 = iter 198 1818314657 := by
  decide +kernel
/-- Cell 8 at j = 1370: u = 419 + 1370*512 = 701859, B = 404270866, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 404270866 = 1 ∧ iter 154 3638437793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404270866 ↔ P 3638437793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 230504879. -/
theorem cell8_meet : iter 23 404270866 = iter 23 3638437793 := by
  decide +kernel
/-- Cell 9 at j = 1370: u = 675 + 1370*1024 = 1403555, B = 808447762, arrivals 163/177. -/
theorem cell9_arrivals :
    iter 163 808447762 = 1 ∧ iter 177 7276029857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808447762 ↔ P 7276029857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 808447762 = iter 176 7276029857 := by
  decide +kernel
/-- Cell 10 at j = 1370: u = 163 + 1370*2048 = 2805923, B = 1616211730, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 1616211730 = 1 ∧ iter 164 14545905569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1616211730 ↔ P 14545905569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 11. -/
theorem cell10_meet : iter 154 1616211730 = iter 154 14545905569 := by
  decide +kernel
/-- Cell 11 at j = 1370: u = 1187 + 1370*4096 = 5612707, B = 3232919314, arrivals 203/111. -/
theorem cell11_arrivals :
    iter 203 3232919314 = 1 ∧ iter 111 29096273825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3232919314 ↔ P 29096273825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 3232919314 = iter 202 29096273825 := by
  decide +kernel
/-- Cell 12 at j = 1370: u = 7331 + 1370*8192 = 11230371, B = 6468693778, arrivals 101/166. -/
theorem cell12_arrivals :
    iter 101 6468693778 = 1 ∧ iter 166 58218244001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6468693778 ↔ P 58218244001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6468693778 ≠ iter k 58218244001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1370: u = 3235 + 1370*16384 = 22449315, B = 12930805522, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 12930805522 = 1 ∧ iter 159 116377249697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12930805522 ↔ P 116377249697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 20503163. -/
theorem cell13_meet : iter 41 12930805522 = iter 41 116377249697 := by
  decide +kernel
/-- Cell 14 at j = 1370: u = 11427 + 1370*32768 = 44903587, B = 25864466194, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 25864466194 = 1 ∧ iter 198 232780195745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25864466194 ↔ P 232780195745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 111233. -/
theorem cell14_meet : iter 105 25864466194 = iter 105 232780195745 := by
  decide +kernel
/-- Cell 16 at j = 1370: u = 27811 + 1370*131072 = 179596451, B = 103447555858, arrivals 162/184. -/
theorem cell16_arrivals :
    iter 162 103447555858 = 1 ∧ iter 184 931028002721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103447555858 ↔ P 931028002721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 103447555858 = iter 183 931028002721 := by
  decide +kernel
/-- Cell 17 at j = 1370: u = 224419 + 1370*262144 = 359361699, B = 206992338706, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 206992338706 = 1 ∧ iter 152 1862931048353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206992338706 ↔ P 1862931048353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 46, value 10256510. -/
theorem cell17_meet : iter 46 206992338706 = iter 46 1862931048353 := by
  decide +kernel
/-- Cell 18 at j = 1370: u = 93347 + 1370*524288 = 718367907, B = 413779914514, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 413779914514 = 1 ∧ iter 172 3724019230625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413779914514 ↔ P 3724019230625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 11. -/
theorem cell18_meet : iter 162 413779914514 = iter 162 3724019230625 := by
  decide +kernel
/-- Cell 28 at j = 1370: u = 409824419 + 1370*452984832 = 620999044259, B = 357695449493266, arrivals 326/242. -/
theorem cell28_arrivals :
    iter 326 357695449493266 = 1 ∧ iter 242 3219259045439393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357695449493266 ↔ P 3219259045439393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 325, value 2. -/
theorem cell28_meet : iter 325 357695449493266 = iter 325 3219259045439393 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1370: [2, 4, 5, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6317074 ≠ iter k 56853665 ∧
    iter k 25262866 ≠ iter k 227365793 ∧
    iter k 50505490 ≠ iter k 454549409 ∧
    iter k 101064466 ≠ iter k 909580193 ∧
    iter k 6468693778 ≠ iter k 58218244001 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1370
