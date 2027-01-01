set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1034.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1034, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1034 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1034.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1034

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










/-- Cell 0 at j = 1034: u = 0 + 1034*2 = 2068, B = 1191250, arrivals 163/98. -/
theorem cell0_arrivals :
    iter 163 1191250 = 1 ∧ iter 98 10721249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191250 ↔ P 10721249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1191250 ≠ iter k 10721249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1034: u = 1 + 1034*4 = 4137, B = 2382994, arrivals 69/153. -/
theorem cell1_arrivals :
    iter 69 2382994 = 1 ∧ iter 153 21446945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2382994 ↔ P 21446945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2382994 = iter 152 21446945 := by
  decide +kernel
/-- Cell 2 at j = 1034: u = 7 + 1034*8 = 8279, B = 4768786, arrivals 97/119. -/
theorem cell2_arrivals :
    iter 97 4768786 = 1 ∧ iter 119 42919073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4768786 ↔ P 42919073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 4768786 = iter 118 42919073 := by
  decide +kernel
/-- Cell 3 at j = 1034: u = 11 + 1034*16 = 16555, B = 9535762, arrivals 117/109. -/
theorem cell3_arrivals :
    iter 117 9535762 = 1 ∧ iter 109 85821857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9535762 ↔ P 85821857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 9535762 = iter 116 85821857 := by
  decide +kernel
/-- Cell 4 at j = 1034: u = 19 + 1034*32 = 33107, B = 19069714, arrivals 99/175. -/
theorem cell4_arrivals :
    iter 99 19069714 = 1 ∧ iter 175 171627425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19069714 ↔ P 171627425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 19069714 = iter 174 171627425 := by
  decide +kernel
/-- Cell 5 at j = 1034: u = 3 + 1034*64 = 66179, B = 38119186, arrivals 103/157. -/
theorem cell5_arrivals :
    iter 103 38119186 = 1 ∧ iter 157 343072673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38119186 ↔ P 343072673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 38119186 = iter 156 343072673 := by
  decide +kernel
/-- Cell 6 at j = 1034: u = 99 + 1034*128 = 132451, B = 76291858, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 76291858 = 1 ∧ iter 185 686626721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76291858 ↔ P 686626721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 64, value 206921. -/
theorem cell6_meet : iter 64 76291858 = iter 64 686626721 := by
  decide +kernel
/-- Cell 7 at j = 1034: u = 35 + 1034*256 = 264739, B = 152489746, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 152489746 = 1 ∧ iter 121 1372407713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152489746 ↔ P 1372407713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 4830320. -/
theorem cell7_meet : iter 24 152489746 = iter 24 1372407713 := by
  decide +kernel
/-- Cell 8 at j = 1034: u = 419 + 1034*512 = 529827, B = 305180434, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 305180434 = 1 ∧ iter 160 2746623905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305180434 ↔ P 2746623905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 6117401. -/
theorem cell8_meet : iter 31 305180434 = iter 31 2746623905 := by
  decide +kernel
/-- Cell 9 at j = 1034: u = 675 + 1034*1024 = 1059491, B = 610266898, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 610266898 = 1 ∧ iter 115 5492402081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610266898 ↔ P 5492402081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 43643. -/
theorem cell9_meet : iter 74 610266898 = iter 74 5492402081 := by
  decide +kernel
/-- Cell 10 at j = 1034: u = 163 + 1034*2048 = 2117795, B = 1219850002, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 1219850002 = 1 ∧ iter 162 10978650017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219850002 ↔ P 10978650017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 32, value 4075355. -/
theorem cell10_meet : iter 32 1219850002 = iter 32 10978650017 := by
  decide +kernel
/-- Cell 11 at j = 1034: u = 1187 + 1034*4096 = 4236451, B = 2440195858, arrivals 220/182. -/
theorem cell11_arrivals :
    iter 220 2440195858 = 1 ∧ iter 182 21961762721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2440195858 ↔ P 21961762721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 2440195858 = iter 219 21961762721 := by
  decide +kernel
/-- Cell 12 at j = 1034: u = 7331 + 1034*8192 = 8477859, B = 4883246866, arrivals 267/332. -/
theorem cell12_arrivals :
    iter 267 4883246866 = 1 ∧ iter 332 43949221793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4883246866 ↔ P 43949221793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4883246866 ≠ iter k 43949221793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1034: u = 3235 + 1034*16384 = 16944291, B = 9759911698, arrivals 138/165. -/
theorem cell13_arrivals :
    iter 138 9759911698 = 1 ∧ iter 165 87839205281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9759911698 ↔ P 87839205281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9759911698 ≠ iter k 87839205281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1034: u = 11427 + 1034*32768 = 33893539, B = 19522678546, arrivals 147/185. -/
theorem cell14_arrivals :
    iter 147 19522678546 = 1 ∧ iter 185 175704106913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19522678546 ↔ P 175704106913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 19522678546 = iter 184 175704106913 := by
  decide +kernel
/-- Cell 16 at j = 1034: u = 27811 + 1034*131072 = 135556259, B = 78080405266, arrivals 187/233. -/
theorem cell16_arrivals :
    iter 187 78080405266 = 1 ∧ iter 233 702723647393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78080405266 ↔ P 702723647393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 78080405266 = iter 232 702723647393 := by
  decide +kernel
/-- Cell 17 at j = 1034: u = 224419 + 1034*262144 = 271281315, B = 156258037522, arrivals 112/272. -/
theorem cell17_arrivals :
    iter 112 156258037522 = 1 ∧ iter 272 1406322337697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156258037522 ↔ P 1406322337697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 271, value 2. -/
theorem cell17_meet : iter 271 156258037522 = iter 271 1406322337697 := by
  decide +kernel
/-- Cell 18 at j = 1034: u = 93347 + 1034*524288 = 542207139, B = 312311312146, arrivals 151/235. -/
theorem cell18_arrivals :
    iter 151 312311312146 = 1 ∧ iter 235 2810801809313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312311312146 ↔ P 2810801809313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 312311312146 = iter 234 2810801809313 := by
  decide +kernel
/-- Cell 28 at j = 1034: u = 409824419 + 1034*452984832 = 468796140707, B = 270026577047314, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 270026577047314 = 1 ∧ iter 259 2430239193425825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270026577047314 ↔ P 2430239193425825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 6350210441. -/
theorem cell28_meet : iter 55 270026577047314 = iter 55 2430239193425825 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1034: [0, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1191250 ≠ iter k 10721249 ∧
    iter k 4883246866 ≠ iter k 43949221793 ∧
    iter k 9759911698 ≠ iter k 87839205281 :=
  ⟨cell0_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1034
