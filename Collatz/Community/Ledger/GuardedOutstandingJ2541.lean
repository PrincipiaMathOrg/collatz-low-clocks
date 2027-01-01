set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2541.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2541, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2541 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2541.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2541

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










/-- Cell 0 at j = 2541: u = 0 + 2541*2 = 5082, B = 2927314, arrivals 93/85. -/
theorem cell0_arrivals :
    iter 93 2927314 = 1 ∧ iter 85 26345825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2927314 ↔ P 26345825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 2. -/
theorem cell0_meet : iter 92 2927314 = iter 92 26345825 := by
  decide +kernel
/-- Cell 1 at j = 2541: u = 1 + 2541*4 = 10165, B = 5855122, arrivals 86/67. -/
theorem cell1_arrivals :
    iter 86 5855122 = 1 ∧ iter 67 52696097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5855122 ↔ P 52696097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5855122 ≠ iter k 52696097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2541: u = 7 + 2541*8 = 20335, B = 11713042, arrivals 87/87. -/
theorem cell2_arrivals :
    iter 87 11713042 = 1 ∧ iter 87 105417377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11713042 ↔ P 105417377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 83576. -/
theorem cell2_meet : iter 42 11713042 = iter 42 105417377 := by
  decide +kernel
/-- Cell 3 at j = 2541: u = 11 + 2541*16 = 40667, B = 23424274, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 23424274 = 1 ∧ iter 104 210818465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23424274 ↔ P 210818465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 11269064. -/
theorem cell3_meet : iter 28 23424274 = iter 28 210818465 := by
  decide +kernel
/-- Cell 4 at j = 2541: u = 19 + 2541*32 = 81331, B = 46846738, arrivals 151/89. -/
theorem cell4_arrivals :
    iter 151 46846738 = 1 ∧ iter 89 421620641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46846738 ↔ P 421620641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 46846738 = iter 150 421620641 := by
  decide +kernel
/-- Cell 5 at j = 2541: u = 3 + 2541*64 = 162627, B = 93673234, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 93673234 = 1 ∧ iter 120 843059105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93673234 ↔ P 843059105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2720. -/
theorem cell5_meet : iter 107 93673234 = iter 107 843059105 := by
  decide +kernel
/-- Cell 6 at j = 2541: u = 99 + 2541*128 = 325347, B = 187399954, arrivals 121/91. -/
theorem cell6_arrivals :
    iter 121 187399954 = 1 ∧ iter 91 1686599585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187399954 ↔ P 1686599585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 187399954 = iter 120 1686599585 := by
  decide +kernel
/-- Cell 7 at j = 2541: u = 35 + 2541*256 = 650531, B = 374705938, arrivals 92/108. -/
theorem cell7_arrivals :
    iter 92 374705938 = 1 ∧ iter 108 3372353441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374705938 ↔ P 3372353441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 107, value 2. -/
theorem cell7_meet : iter 107 374705938 = iter 107 3372353441 := by
  decide +kernel
/-- Cell 8 at j = 2541: u = 419 + 2541*512 = 1301411, B = 749612818, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 749612818 = 1 ∧ iter 155 6746515361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749612818 ↔ P 6746515361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 1128233. -/
theorem cell8_meet : iter 49 749612818 = iter 49 6746515361 := by
  decide +kernel
/-- Cell 9 at j = 2541: u = 675 + 2541*1024 = 2602659, B = 1499131666, arrivals 156/124. -/
theorem cell9_arrivals :
    iter 156 1499131666 = 1 ∧ iter 124 13492184993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1499131666 ↔ P 13492184993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1499131666 = iter 155 13492184993 := by
  decide +kernel
/-- Cell 10 at j = 2541: u = 163 + 2541*2048 = 5204131, B = 2997579538, arrivals 225/168. -/
theorem cell10_arrivals :
    iter 225 2997579538 = 1 ∧ iter 168 26978215841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2997579538 ↔ P 26978215841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2997579538 ≠ iter k 26978215841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2541: u = 1187 + 2541*4096 = 10409123, B = 5995654930, arrivals 215/215. -/
theorem cell11_arrivals :
    iter 215 5995654930 = 1 ∧ iter 215 53960894369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5995654930 ↔ P 53960894369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 34850. -/
theorem cell11_meet : iter 122 5995654930 = iter 122 53960894369 := by
  decide +kernel
/-- Cell 12 at j = 2541: u = 7331 + 2541*8192 = 20823203, B = 11994165010, arrivals 97/143. -/
theorem cell12_arrivals :
    iter 97 11994165010 = 1 ∧ iter 143 107947485089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11994165010 ↔ P 107947485089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 11994165010 = iter 142 107947485089 := by
  decide +kernel
/-- Cell 13 at j = 2541: u = 3235 + 2541*16384 = 41634979, B = 23981747986, arrivals 144/128. -/
theorem cell13_arrivals :
    iter 144 23981747986 = 1 ∧ iter 128 215835731873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23981747986 ↔ P 215835731873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 23981747986 = iter 143 215835731873 := by
  decide +kernel
/-- Cell 14 at j = 2541: u = 11427 + 2541*32768 = 83274915, B = 47966351122, arrivals 161/199. -/
theorem cell14_arrivals :
    iter 161 47966351122 = 1 ∧ iter 199 431697160097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47966351122 ↔ P 431697160097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 47966351122 = iter 198 431697160097 := by
  decide +kernel
/-- Cell 16 at j = 2541: u = 27811 + 2541*131072 = 333081763, B = 191855095570, arrivals 228/228. -/
theorem cell16_arrivals :
    iter 228 191855095570 = 1 ∧ iter 228 1726695860129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191855095570 ↔ P 1726695860129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 40060127. -/
theorem cell16_meet : iter 36 191855095570 = iter 36 1726695860129 := by
  decide +kernel
/-- Cell 17 at j = 2541: u = 224419 + 2541*262144 = 666332323, B = 383807418130, arrivals 102/164. -/
theorem cell17_arrivals :
    iter 102 383807418130 = 1 ∧ iter 164 3454266763169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383807418130 ↔ P 3454266763169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 383807418130 = iter 163 3454266763169 := by
  decide +kernel
/-- Cell 18 at j = 2541: u = 93347 + 2541*524288 = 1332309155, B = 767410073362, arrivals 100/203. -/
theorem cell18_arrivals :
    iter 100 767410073362 = 1 ∧ iter 203 6906690660257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767410073362 ↔ P 6906690660257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 767410073362 ≠ iter k 6906690660257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2541: u = 409824419 + 2541*452984832 = 1151444282531, B = 663231906737938, arrivals 162/303. -/
theorem cell28_arrivals :
    iter 162 663231906737938 = 1 ∧ iter 303 5969087160641441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663231906737938 ↔ P 5969087160641441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 663231906737938 ≠ iter k 5969087160641441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2541: [1, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5855122 ≠ iter k 52696097 ∧
    iter k 2997579538 ≠ iter k 26978215841 ∧
    iter k 767410073362 ≠ iter k 6906690660257 ∧
    iter k 663231906737938 ≠ iter k 5969087160641441 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2541
