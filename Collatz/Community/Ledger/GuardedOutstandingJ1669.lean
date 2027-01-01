set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1669.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1669, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1669 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1669.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1669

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










/-- Cell 0 at j = 1669: u = 0 + 1669*2 = 3338, B = 1922770, arrivals 113/67. -/
theorem cell0_arrivals :
    iter 113 1922770 = 1 ∧ iter 67 17304929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1922770 ↔ P 17304929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1922770 = iter 112 17304929 := by
  decide +kernel
/-- Cell 1 at j = 1669: u = 1 + 1669*4 = 6677, B = 3846034, arrivals 114/122. -/
theorem cell1_arrivals :
    iter 114 3846034 = 1 ∧ iter 122 34614305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3846034 ↔ P 34614305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 3846034 = iter 121 34614305 := by
  decide +kernel
/-- Cell 2 at j = 1669: u = 7 + 1669*8 = 13359, B = 7694866, arrivals 142/123. -/
theorem cell2_arrivals :
    iter 142 7694866 = 1 ∧ iter 123 69253793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7694866 ↔ P 69253793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7694866 ≠ iter k 69253793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1669: u = 11 + 1669*16 = 26715, B = 15387922, arrivals 162/162. -/
theorem cell3_arrivals :
    iter 162 15387922 = 1 ∧ iter 162 138491297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15387922 ↔ P 138491297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 548363. -/
theorem cell3_meet : iter 27 15387922 = iter 27 138491297 := by
  decide +kernel
/-- Cell 4 at j = 1669: u = 19 + 1669*32 = 53427, B = 30774034, arrivals 106/163. -/
theorem cell4_arrivals :
    iter 106 30774034 = 1 ∧ iter 163 276966305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30774034 ↔ P 276966305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30774034 ≠ iter k 276966305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1669: u = 3 + 1669*64 = 106819, B = 61527826, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 61527826 = 1 ∧ iter 164 553750433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61527826 ↔ P 553750433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 11100035. -/
theorem cell5_meet : iter 31 61527826 = iter 31 553750433 := by
  decide +kernel
/-- Cell 6 at j = 1669: u = 99 + 1669*128 = 213731, B = 123109138, arrivals 173/127. -/
theorem cell6_arrivals :
    iter 173 123109138 = 1 ∧ iter 127 1107982241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123109138 ↔ P 1107982241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 123109138 = iter 172 1107982241 := by
  decide +kernel
/-- Cell 7 at j = 1669: u = 35 + 1669*256 = 427299, B = 246124306, arrivals 131/74. -/
theorem cell7_arrivals :
    iter 131 246124306 = 1 ∧ iter 74 2215118753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246124306 ↔ P 2215118753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 246124306 ≠ iter k 2215118753 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1669: u = 419 + 1669*512 = 854947, B = 492449554, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 492449554 = 1 ∧ iter 129 4432045985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492449554 ↔ P 4432045985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 12493298. -/
theorem cell8_meet : iter 37 492449554 = iter 37 4432045985 := by
  decide +kernel
/-- Cell 9 at j = 1669: u = 675 + 1669*1024 = 1709731, B = 984805138, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 984805138 = 1 ∧ iter 168 8863246241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984805138 ↔ P 8863246241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 929. -/
theorem cell9_meet : iter 85 984805138 = iter 85 8863246241 := by
  decide +kernel
/-- Cell 10 at j = 1669: u = 163 + 1669*2048 = 3418275, B = 1968926482, arrivals 145/169. -/
theorem cell10_arrivals :
    iter 145 1968926482 = 1 ∧ iter 169 17720338337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1968926482 ↔ P 17720338337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 1968926482 = iter 168 17720338337 := by
  decide +kernel
/-- Cell 11 at j = 1669: u = 1187 + 1669*4096 = 6837411, B = 3938348818, arrivals 132/170. -/
theorem cell11_arrivals :
    iter 132 3938348818 = 1 ∧ iter 170 35445139361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3938348818 ↔ P 35445139361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 3938348818 = iter 169 35445139361 := by
  decide +kernel
/-- Cell 12 at j = 1669: u = 7331 + 1669*8192 = 13679779, B = 7879552786, arrivals 163/171. -/
theorem cell12_arrivals :
    iter 163 7879552786 = 1 ∧ iter 171 70915975073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7879552786 ↔ P 70915975073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7879552786 = iter 170 70915975073 := by
  decide +kernel
/-- Cell 13 at j = 1669: u = 3235 + 1669*16384 = 27348131, B = 15752523538, arrivals 96/180. -/
theorem cell13_arrivals :
    iter 96 15752523538 = 1 ∧ iter 180 141772711841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15752523538 ↔ P 141772711841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 15752523538 = iter 179 141772711841 := by
  decide +kernel
/-- Cell 14 at j = 1669: u = 11427 + 1669*32768 = 54701219, B = 31507902226, arrivals 135/165. -/
theorem cell14_arrivals :
    iter 135 31507902226 = 1 ∧ iter 165 283571120033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31507902226 ↔ P 283571120033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 31507902226 = iter 164 283571120033 := by
  decide +kernel
/-- Cell 16 at j = 1669: u = 27811 + 1669*131072 = 218786979, B = 126021299986, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 126021299986 = 1 ∧ iter 151 1134191699873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126021299986 ↔ P 1134191699873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 82, value 316838. -/
theorem cell16_meet : iter 82 126021299986 = iter 82 1134191699873 := by
  decide +kernel
/-- Cell 17 at j = 1669: u = 224419 + 1669*262144 = 437742755, B = 252139826962, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 252139826962 = 1 ∧ iter 152 2269258442657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252139826962 ↔ P 2269258442657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 2814230. -/
theorem cell17_meet : iter 64 252139826962 = iter 64 2269258442657 := by
  decide +kernel
/-- Cell 18 at j = 1669: u = 93347 + 1669*524288 = 875130019, B = 504074891026, arrivals 185/188. -/
theorem cell18_arrivals :
    iter 185 504074891026 = 1 ∧ iter 188 4536674019233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504074891026 ↔ P 4536674019233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 504074891026 ≠ iter k 4536674019233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1669: u = 409824419 + 1669*452984832 = 756441509027, B = 435710309199634, arrivals 174/266. -/
theorem cell28_arrivals :
    iter 174 435710309199634 = 1 ∧ iter 266 3921392782796705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435710309199634 ↔ P 3921392782796705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 265, value 2. -/
theorem cell28_meet : iter 265 435710309199634 = iter 265 3921392782796705 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1669: [2, 4, 7, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7694866 ≠ iter k 69253793 ∧
    iter k 30774034 ≠ iter k 276966305 ∧
    iter k 246124306 ≠ iter k 2215118753 ∧
    iter k 504074891026 ≠ iter k 4536674019233 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1669
