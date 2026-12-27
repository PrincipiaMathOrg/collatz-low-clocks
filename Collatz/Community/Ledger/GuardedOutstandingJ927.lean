set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 927.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 927, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 927 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 927.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ927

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










/-- Cell 0 at j = 927: u = 0 + 927*2 = 1854, B = 1067986, arrivals 155/166. -/
theorem cell0_arrivals :
    iter 155 1067986 = 1 ∧ iter 166 9611873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067986 ↔ P 9611873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1067986 ≠ iter k 9611873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 927: u = 1 + 927*4 = 3709, B = 2136466, arrivals 194/102. -/
theorem cell1_arrivals :
    iter 194 2136466 = 1 ∧ iter 102 19228193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2136466 ↔ P 19228193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 2136466 = iter 193 19228193 := by
  decide +kernel
/-- Cell 2 at j = 927: u = 7 + 927*8 = 7423, B = 4275730, arrivals 100/157. -/
theorem cell2_arrivals :
    iter 100 4275730 = 1 ∧ iter 157 38481569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4275730 ↔ P 38481569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4275730 ≠ iter k 38481569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 927: u = 11 + 927*16 = 14843, B = 8549650, arrivals 101/158. -/
theorem cell3_arrivals :
    iter 101 8549650 = 1 ∧ iter 158 76946849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8549650 ↔ P 76946849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8549650 ≠ iter k 76946849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 927: u = 19 + 927*32 = 29683, B = 17097490, arrivals 56/186. -/
theorem cell4_arrivals :
    iter 56 17097490 = 1 ∧ iter 186 153877409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17097490 ↔ P 153877409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 17097490 = iter 185 153877409 := by
  decide +kernel
/-- Cell 5 at j = 927: u = 3 + 927*64 = 59331, B = 34174738, arrivals 244/160. -/
theorem cell5_arrivals :
    iter 244 34174738 = 1 ∧ iter 160 307572641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34174738 ↔ P 307572641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 243, value 2. -/
theorem cell5_meet : iter 243 34174738 = iter 243 307572641 := by
  decide +kernel
/-- Cell 6 at j = 927: u = 99 + 927*128 = 118755, B = 68402962, arrivals 88/88. -/
theorem cell6_arrivals :
    iter 88 68402962 = 1 ∧ iter 88 615626657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68402962 ↔ P 615626657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 43436. -/
theorem cell6_meet : iter 55 68402962 = iter 55 615626657 := by
  decide +kernel
/-- Cell 7 at j = 927: u = 35 + 927*256 = 237347, B = 136711954, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 136711954 = 1 ∧ iter 162 1230407585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136711954 ↔ P 1230407585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 30794924. -/
theorem cell7_meet : iter 18 136711954 = iter 18 1230407585 := by
  decide +kernel
/-- Cell 8 at j = 927: u = 419 + 927*512 = 475043, B = 273624850, arrivals 63/247. -/
theorem cell8_arrivals :
    iter 63 273624850 = 1 ∧ iter 247 2462623649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273624850 ↔ P 2462623649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 246, value 2. -/
theorem cell8_meet : iter 246 273624850 = iter 246 2462623649 := by
  decide +kernel
/-- Cell 9 at j = 927: u = 675 + 927*1024 = 949923, B = 547155730, arrivals 107/75. -/
theorem cell9_arrivals :
    iter 107 547155730 = 1 ∧ iter 75 4924401569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547155730 ↔ P 4924401569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 2. -/
theorem cell9_meet : iter 106 547155730 = iter 106 4924401569 := by
  decide +kernel
/-- Cell 10 at j = 927: u = 163 + 927*2048 = 1898659, B = 1093627666, arrivals 165/165. -/
theorem cell10_arrivals :
    iter 165 1093627666 = 1 ∧ iter 165 9842648993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093627666 ↔ P 9842648993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 3863. -/
theorem cell10_meet : iter 72 1093627666 = iter 72 9842648993 := by
  decide +kernel
/-- Cell 11 at j = 927: u = 1187 + 927*4096 = 3798179, B = 2187751186, arrivals 112/204. -/
theorem cell11_arrivals :
    iter 112 2187751186 = 1 ∧ iter 204 19689760673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2187751186 ↔ P 19689760673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 2187751186 = iter 203 19689760673 := by
  decide +kernel
/-- Cell 12 at j = 927: u = 7331 + 927*8192 = 7601315, B = 4378357522, arrivals 159/205. -/
theorem cell12_arrivals :
    iter 159 4378357522 = 1 ∧ iter 205 39405217697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4378357522 ↔ P 39405217697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 4378357522 = iter 204 39405217697 := by
  decide +kernel
/-- Cell 13 at j = 927: u = 3235 + 927*16384 = 15191203, B = 8750133010, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 8750133010 = 1 ∧ iter 168 78751197089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8750133010 ↔ P 78751197089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 47. -/
theorem cell13_meet : iter 102 8750133010 = iter 102 78751197089 := by
  decide +kernel
/-- Cell 14 at j = 927: u = 11427 + 927*32768 = 30387363, B = 17503121170, arrivals 150/131. -/
theorem cell14_arrivals :
    iter 150 17503121170 = 1 ∧ iter 131 157528090529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17503121170 ↔ P 157528090529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17503121170 ≠ iter k 157528090529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 927: u = 27811 + 927*131072 = 121531555, B = 70002175762, arrivals 117/133. -/
theorem cell16_arrivals :
    iter 117 70002175762 = 1 ∧ iter 133 630019581857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70002175762 ↔ P 630019581857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 2. -/
theorem cell16_meet : iter 132 70002175762 = iter 132 630019581857 := by
  decide +kernel
/-- Cell 17 at j = 927: u = 224419 + 927*262144 = 243231907, B = 140101578514, arrivals 99/137. -/
theorem cell17_arrivals :
    iter 99 140101578514 = 1 ∧ iter 137 1260914206625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140101578514 ↔ P 1260914206625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 136, value 2. -/
theorem cell17_meet : iter 136 140101578514 = iter 136 1260914206625 := by
  decide +kernel
/-- Cell 18 at j = 927: u = 93347 + 927*524288 = 486108323, B = 279998394130, arrivals 165/119. -/
theorem cell18_arrivals :
    iter 165 279998394130 = 1 ∧ iter 119 2519985547169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279998394130 ↔ P 2519985547169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 279998394130 = iter 164 2519985547169 := by
  decide +kernel
/-- Cell 28 at j = 927: u = 409824419 + 927*452984832 = 420326763683, B = 242108215881490, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 242108215881490 = 1 ∧ iter 205 2178973942933409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242108215881490 ↔ P 2178973942933409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 122, value 1930304. -/
theorem cell28_meet : iter 122 242108215881490 = iter 122 2178973942933409 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 927: [0, 2, 3, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1067986 ≠ iter k 9611873 ∧
    iter k 4275730 ≠ iter k 38481569 ∧
    iter k 8549650 ≠ iter k 76946849 ∧
    iter k 17503121170 ≠ iter k 157528090529 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ927
