set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 716.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 716, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 716 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 716.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ716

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










/-- Cell 0 at j = 716: u = 0 + 716*2 = 1432, B = 824914, arrivals 61/142. -/
theorem cell0_arrivals :
    iter 61 824914 = 1 ∧ iter 142 7424225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824914 ↔ P 7424225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 824914 ≠ iter k 7424225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 716: u = 1 + 716*4 = 2865, B = 1650322, arrivals 81/124. -/
theorem cell1_arrivals :
    iter 81 1650322 = 1 ∧ iter 124 14852897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1650322 ↔ P 14852897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1650322 ≠ iter k 14852897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 716: u = 7 + 716*8 = 5735, B = 3303442, arrivals 98/220. -/
theorem cell2_arrivals :
    iter 98 3303442 = 1 ∧ iter 220 29730977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3303442 ↔ P 29730977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 219, value 2. -/
theorem cell2_meet : iter 219 3303442 = iter 219 29730977 := by
  decide +kernel
/-- Cell 3 at j = 716: u = 11 + 716*16 = 11467, B = 6605074, arrivals 99/183. -/
theorem cell3_arrivals :
    iter 99 6605074 = 1 ∧ iter 183 59445665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6605074 ↔ P 59445665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 6605074 = iter 182 59445665 := by
  decide +kernel
/-- Cell 4 at j = 716: u = 19 + 716*32 = 22931, B = 13208338, arrivals 100/62. -/
theorem cell4_arrivals :
    iter 100 13208338 = 1 ∧ iter 62 118875041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13208338 ↔ P 118875041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 13208338 = iter 99 118875041 := by
  decide +kernel
/-- Cell 5 at j = 716: u = 3 + 716*64 = 45827, B = 26396434, arrivals 204/120. -/
theorem cell5_arrivals :
    iter 204 26396434 = 1 ∧ iter 120 237567905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26396434 ↔ P 237567905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 203, value 2. -/
theorem cell5_meet : iter 203 26396434 = iter 203 237567905 := by
  decide +kernel
/-- Cell 6 at j = 716: u = 99 + 716*128 = 91747, B = 52846354, arrivals 140/224. -/
theorem cell6_arrivals :
    iter 140 52846354 = 1 ∧ iter 224 475617185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52846354 ↔ P 475617185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 223, value 2. -/
theorem cell6_meet : iter 223 52846354 = iter 223 475617185 := by
  decide +kernel
/-- Cell 7 at j = 716: u = 35 + 716*256 = 183331, B = 105598738, arrivals 68/68. -/
theorem cell7_arrivals :
    iter 68 105598738 = 1 ∧ iter 68 950388641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105598738 ↔ P 950388641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10571798. -/
theorem cell7_meet : iter 16 105598738 = iter 16 950388641 := by
  decide +kernel
/-- Cell 8 at j = 716: u = 419 + 716*512 = 367011, B = 211398418, arrivals 134/104. -/
theorem cell8_arrivals :
    iter 134 211398418 = 1 ∧ iter 104 1902585761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211398418 ↔ P 1902585761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 211398418 = iter 133 1902585761 := by
  decide +kernel
/-- Cell 9 at j = 716: u = 675 + 716*1024 = 733859, B = 422702866, arrivals 105/162. -/
theorem cell9_arrivals :
    iter 105 422702866 = 1 ∧ iter 162 3804325793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422702866 ↔ P 3804325793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 422702866 ≠ iter k 3804325793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 716: u = 163 + 716*2048 = 1466531, B = 844721938, arrivals 71/133. -/
theorem cell10_arrivals :
    iter 71 844721938 = 1 ∧ iter 133 7602497441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844721938 ↔ P 7602497441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 844721938 = iter 132 7602497441 := by
  decide +kernel
/-- Cell 11 at j = 716: u = 1187 + 716*4096 = 2933923, B = 1689939730, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 1689939730 = 1 ∧ iter 153 15209457569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1689939730 ↔ P 15209457569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 815762. -/
theorem cell11_meet : iter 76 1689939730 = iter 76 15209457569 := by
  decide +kernel
/-- Cell 12 at j = 716: u = 7331 + 716*8192 = 5872803, B = 3382734610, arrivals 119/211. -/
theorem cell12_arrivals :
    iter 119 3382734610 = 1 ∧ iter 211 30444611489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3382734610 ↔ P 30444611489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 3382734610 = iter 210 30444611489 := by
  decide +kernel
/-- Cell 13 at j = 716: u = 3235 + 716*16384 = 11734179, B = 6758887186, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 6758887186 = 1 ∧ iter 155 60829984673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6758887186 ↔ P 60829984673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 93, value 4409516. -/
theorem cell13_meet : iter 93 6758887186 = iter 93 60829984673 := by
  decide +kernel
/-- Cell 14 at j = 716: u = 11427 + 716*32768 = 23473315, B = 13520629522, arrivals 213/148. -/
theorem cell14_arrivals :
    iter 213 13520629522 = 1 ∧ iter 148 121685665697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13520629522 ↔ P 121685665697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13520629522 ≠ iter k 121685665697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 716: u = 27811 + 716*131072 = 93875363, B = 54072209170, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 54072209170 = 1 ∧ iter 177 486649882529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54072209170 ↔ P 486649882529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 114316292. -/
theorem cell16_meet : iter 39 54072209170 = iter 39 486649882529 := by
  decide +kernel
/-- Cell 17 at j = 716: u = 224419 + 716*262144 = 187919523, B = 108241645330, arrivals 140/216. -/
theorem cell17_arrivals :
    iter 140 108241645330 = 1 ∧ iter 216 974174807969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108241645330 ↔ P 974174807969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 108241645330 = iter 215 974174807969 := by
  decide +kernel
/-- Cell 18 at j = 716: u = 93347 + 716*524288 = 375483555, B = 216278527762, arrivals 171/144. -/
theorem cell18_arrivals :
    iter 171 216278527762 = 1 ∧ iter 144 1946506749857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216278527762 ↔ P 1946506749857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 216278527762 ≠ iter k 1946506749857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 716: u = 409824419 + 716*452984832 = 324746964131, B = 187054251339538, arrivals 168/230. -/
theorem cell28_arrivals :
    iter 168 187054251339538 = 1 ∧ iter 230 1683488262055841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187054251339538 ↔ P 1683488262055841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 187054251339538 = iter 229 1683488262055841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 716: [0, 1, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 824914 ≠ iter k 7424225 ∧
    iter k 1650322 ≠ iter k 14852897 ∧
    iter k 422702866 ≠ iter k 3804325793 ∧
    iter k 13520629522 ≠ iter k 121685665697 ∧
    iter k 216278527762 ≠ iter k 1946506749857 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ716
