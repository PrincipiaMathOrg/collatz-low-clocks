set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4112.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4112, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4112 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4112.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4112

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










/-- Cell 0 at j = 4112: u = 0 + 4112*2 = 8224, B = 4737106, arrivals 84/154. -/
theorem cell0_arrivals :
    iter 84 4737106 = 1 ∧ iter 154 42633953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4737106 ↔ P 42633953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4737106 = iter 153 42633953 := by
  decide +kernel
/-- Cell 1 at j = 4112: u = 1 + 4112*4 = 16449, B = 9474706, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 9474706 = 1 ∧ iter 101 85272353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9474706 ↔ P 85272353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 63308. -/
theorem cell1_meet : iter 31 9474706 = iter 31 85272353 := by
  decide +kernel
/-- Cell 2 at j = 4112: u = 7 + 4112*8 = 32903, B = 18952210, arrivals 102/175. -/
theorem cell2_arrivals :
    iter 102 18952210 = 1 ∧ iter 175 170569889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18952210 ↔ P 170569889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18952210 ≠ iter k 170569889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4112: u = 11 + 4112*16 = 65803, B = 37902610, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 37902610 = 1 ∧ iter 103 341123489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37902610 ↔ P 341123489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 1850402. -/
theorem cell3_meet : iter 63 37902610 = iter 63 341123489 := by
  decide +kernel
/-- Cell 4 at j = 4112: u = 19 + 4112*32 = 131603, B = 75803410, arrivals 104/150. -/
theorem cell4_arrivals :
    iter 104 75803410 = 1 ∧ iter 150 682230689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75803410 ↔ P 682230689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 75803410 = iter 149 682230689 := by
  decide +kernel
/-- Cell 5 at j = 4112: u = 3 + 4112*64 = 263171, B = 151586578, arrivals 124/159. -/
theorem cell5_arrivals :
    iter 124 151586578 = 1 ∧ iter 159 1364279201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151586578 ↔ P 1364279201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 151586578 ≠ iter k 1364279201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4112: u = 99 + 4112*128 = 526435, B = 303226642, arrivals 152/106. -/
theorem cell6_arrivals :
    iter 152 303226642 = 1 ∧ iter 106 2729039777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303226642 ↔ P 2729039777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 303226642 = iter 151 2729039777 := by
  decide +kernel
/-- Cell 7 at j = 4112: u = 35 + 4112*256 = 1052707, B = 606359314, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 606359314 = 1 ∧ iter 161 5457233825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606359314 ↔ P 5457233825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60704399. -/
theorem cell7_meet : iter 16 606359314 = iter 16 5457233825 := by
  decide +kernel
/-- Cell 8 at j = 4112: u = 419 + 4112*512 = 2105763, B = 1212919570, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1212919570 = 1 ∧ iter 108 10916276129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212919570 ↔ P 10916276129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 91071686. -/
theorem cell8_meet : iter 18 1212919570 = iter 18 10916276129 := by
  decide +kernel
/-- Cell 9 at j = 4112: u = 675 + 4112*1024 = 4211363, B = 2425745170, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2425745170 = 1 ∧ iter 128 21831706529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2425745170 ↔ P 21831706529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 9735887. -/
theorem cell9_meet : iter 46 2425745170 = iter 46 21831706529 := by
  decide +kernel
/-- Cell 10 at j = 4112: u = 163 + 4112*2048 = 8421539, B = 4850806546, arrivals 137/164. -/
theorem cell10_arrivals :
    iter 137 4850806546 = 1 ∧ iter 164 43657258913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4850806546 ↔ P 43657258913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4850806546 ≠ iter k 43657258913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4112: u = 1187 + 4112*4096 = 16843939, B = 9702108946, arrivals 111/157. -/
theorem cell11_arrivals :
    iter 111 9702108946 = 1 ∧ iter 157 87318980513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9702108946 ↔ P 87318980513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9702108946 = iter 156 87318980513 := by
  decide +kernel
/-- Cell 12 at j = 4112: u = 7331 + 4112*8192 = 33692835, B = 19407073042, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 19407073042 = 1 ∧ iter 185 174663657377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19407073042 ↔ P 174663657377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 47. -/
theorem cell12_meet : iter 119 19407073042 = iter 119 174663657377 := by
  decide +kernel
/-- Cell 13 at j = 4112: u = 3235 + 4112*16384 = 67374243, B = 38807564050, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 38807564050 = 1 ∧ iter 132 349268076449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38807564050 ↔ P 349268076449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 369201032. -/
theorem cell13_meet : iter 40 38807564050 = iter 40 349268076449 := by
  decide +kernel
/-- Cell 14 at j = 4112: u = 11427 + 4112*32768 = 134753443, B = 77617983250, arrivals 133/168. -/
theorem cell14_arrivals :
    iter 133 77617983250 = 1 ∧ iter 168 698561849249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77617983250 ↔ P 698561849249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77617983250 ≠ iter k 698561849249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4112: u = 27811 + 4112*131072 = 538995875, B = 310461624082, arrivals 135/219. -/
theorem cell16_arrivals :
    iter 135 310461624082 = 1 ∧ iter 219 2794154616737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310461624082 ↔ P 2794154616737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 310461624082 = iter 218 2794154616737 := by
  decide +kernel
/-- Cell 17 at j = 4112: u = 224419 + 4112*262144 = 1078160547, B = 621020475154, arrivals 163/152. -/
theorem cell17_arrivals :
    iter 163 621020475154 = 1 ∧ iter 152 5589184276385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621020475154 ↔ P 5589184276385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 621020475154 ≠ iter k 5589184276385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4112: u = 93347 + 4112*524288 = 2155965603, B = 1241836187410, arrivals 256/186. -/
theorem cell18_arrivals :
    iter 256 1241836187410 = 1 ∧ iter 186 11176525686689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241836187410 ↔ P 11176525686689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 1241836187410 = iter 255 11176525686689 := by
  decide +kernel
/-- Cell 28 at j = 4112: u = 409824419 + 4112*452984832 = 1863083453603, B = 1073136069275410, arrivals 280/280. -/
theorem cell28_arrivals :
    iter 280 1073136069275410 = 1 ∧ iter 280 9658224623478689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073136069275410 ↔ P 9658224623478689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 1914267327185. -/
theorem cell28_meet : iter 44 1073136069275410 = iter 44 9658224623478689 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4112: [2, 5, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18952210 ≠ iter k 170569889 ∧
    iter k 151586578 ≠ iter k 1364279201 ∧
    iter k 4850806546 ≠ iter k 43657258913 ∧
    iter k 77617983250 ≠ iter k 698561849249 ∧
    iter k 621020475154 ≠ iter k 5589184276385 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4112
