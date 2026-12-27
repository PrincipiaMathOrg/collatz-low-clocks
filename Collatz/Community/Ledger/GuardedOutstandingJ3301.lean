set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3301.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3301, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3301 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3301.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3301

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










/-- Cell 0 at j = 3301: u = 0 + 3301*2 = 6602, B = 3802834, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3802834 = 1 ∧ iter 87 34225505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3802834 ↔ P 34225505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 321227. -/
theorem cell0_meet : iter 21 3802834 = iter 21 34225505 := by
  decide +kernel
/-- Cell 1 at j = 3301: u = 1 + 3301*4 = 13205, B = 7606162, arrivals 72/61. -/
theorem cell1_arrivals :
    iter 72 7606162 = 1 ∧ iter 61 68455457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7606162 ↔ P 68455457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7606162 ≠ iter k 68455457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3301: u = 7 + 3301*8 = 26415, B = 15215122, arrivals 181/181. -/
theorem cell2_arrivals :
    iter 181 15215122 = 1 ∧ iter 181 136936097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15215122 ↔ P 136936097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 1760717. -/
theorem cell2_meet : iter 57 15215122 = iter 57 136936097 := by
  decide +kernel
/-- Cell 3 at j = 3301: u = 11 + 3301*16 = 52827, B = 30428434, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 30428434 = 1 ∧ iter 106 273855905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30428434 ↔ P 273855905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 7710896. -/
theorem cell3_meet : iter 21 30428434 = iter 21 273855905 := by
  decide +kernel
/-- Cell 4 at j = 3301: u = 19 + 3301*32 = 105651, B = 60855058, arrivals 126/75. -/
theorem cell4_arrivals :
    iter 126 60855058 = 1 ∧ iter 75 547695521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60855058 ↔ P 547695521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60855058 ≠ iter k 547695521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3301: u = 3 + 3301*64 = 211267, B = 121689874, arrivals 176/127. -/
theorem cell5_arrivals :
    iter 176 121689874 = 1 ∧ iter 127 1095208865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121689874 ↔ P 1095208865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121689874 ≠ iter k 1095208865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3301: u = 99 + 3301*128 = 422627, B = 243433234, arrivals 185/128. -/
theorem cell6_arrivals :
    iter 185 243433234 = 1 ∧ iter 128 2190899105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243433234 ↔ P 2190899105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 243433234 ≠ iter k 2190899105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3301: u = 35 + 3301*256 = 845091, B = 486772498, arrivals 132/194. -/
theorem cell7_arrivals :
    iter 132 486772498 = 1 ∧ iter 194 4380952481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486772498 ↔ P 4380952481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 486772498 = iter 193 4380952481 := by
  decide +kernel
/-- Cell 8 at j = 3301: u = 419 + 3301*512 = 1690531, B = 973745938, arrivals 79/168. -/
theorem cell8_arrivals :
    iter 79 973745938 = 1 ∧ iter 168 8763713441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973745938 ↔ P 8763713441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 973745938 ≠ iter k 8763713441 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3301: u = 675 + 3301*1024 = 3380899, B = 1947397906, arrivals 131/80. -/
theorem cell9_arrivals :
    iter 131 1947397906 = 1 ∧ iter 80 17526581153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1947397906 ↔ P 17526581153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1947397906 ≠ iter k 17526581153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3301: u = 163 + 3301*2048 = 6760611, B = 3894112018, arrivals 208/216. -/
theorem cell10_arrivals :
    iter 208 3894112018 = 1 ∧ iter 216 35047008161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3894112018 ↔ P 35047008161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 3894112018 = iter 215 35047008161 := by
  decide +kernel
/-- Cell 11 at j = 3301: u = 1187 + 3301*4096 = 13522083, B = 7788719890, arrivals 144/171. -/
theorem cell11_arrivals :
    iter 144 7788719890 = 1 ∧ iter 171 70098479009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7788719890 ↔ P 70098479009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7788719890 ≠ iter k 70098479009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3301: u = 7331 + 3301*8192 = 27049123, B = 15580294930, arrivals 191/191. -/
theorem cell12_arrivals :
    iter 191 15580294930 = 1 ∧ iter 191 140222654369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15580294930 ↔ P 140222654369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 125. -/
theorem cell12_meet : iter 122 15580294930 = iter 122 140222654369 := by
  decide +kernel
/-- Cell 13 at j = 3301: u = 3235 + 3301*16384 = 54086819, B = 31154007826, arrivals 135/138. -/
theorem cell13_arrivals :
    iter 135 31154007826 = 1 ∧ iter 138 280386070433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31154007826 ↔ P 280386070433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31154007826 ≠ iter k 280386070433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3301: u = 11427 + 3301*32768 = 108178595, B = 62310870802, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 62310870802 = 1 ∧ iter 139 560797837217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62310870802 ↔ P 560797837217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 1778408804. -/
theorem cell14_meet : iter 40 62310870802 = iter 40 560797837217 := by
  decide +kernel
/-- Cell 16 at j = 3301: u = 27811 + 3301*131072 = 432696483, B = 249233174290, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 249233174290 = 1 ∧ iter 138 2243098568609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249233174290 ↔ P 2243098568609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 116, value 524. -/
theorem cell16_meet : iter 116 249233174290 = iter 116 2243098568609 := by
  decide +kernel
/-- Cell 17 at j = 3301: u = 224419 + 3301*262144 = 865561763, B = 498563575570, arrivals 196/139. -/
theorem cell17_arrivals :
    iter 196 498563575570 = 1 ∧ iter 139 4487072180129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498563575570 ↔ P 4487072180129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 498563575570 ≠ iter k 4487072180129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3301: u = 93347 + 3301*524288 = 1730768035, B = 996922388242, arrivals 178/292. -/
theorem cell18_arrivals :
    iter 178 996922388242 = 1 ∧ iter 292 8972301494177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996922388242 ↔ P 8972301494177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 291, value 2. -/
theorem cell18_meet : iter 291 996922388242 = iter 291 8972301494177 := by
  decide +kernel
/-- Cell 28 at j = 3301: u = 409824419 + 3301*452984832 = 1495712754851, B = 861530546794258, arrivals 145/145. -/
theorem cell28_arrivals :
    iter 145 861530546794258 = 1 ∧ iter 145 7753774921148321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861530546794258 ↔ P 7753774921148321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 75891554327. -/
theorem cell28_meet : iter 42 861530546794258 = iter 42 7753774921148321 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3301: [1, 4, 5, 6, 8, 9, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7606162 ≠ iter k 68455457 ∧
    iter k 60855058 ≠ iter k 547695521 ∧
    iter k 121689874 ≠ iter k 1095208865 ∧
    iter k 243433234 ≠ iter k 2190899105 ∧
    iter k 973745938 ≠ iter k 8763713441 ∧
    iter k 1947397906 ≠ iter k 17526581153 ∧
    iter k 7788719890 ≠ iter k 70098479009 ∧
    iter k 31154007826 ≠ iter k 280386070433 ∧
    iter k 498563575570 ≠ iter k 4487072180129 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3301
