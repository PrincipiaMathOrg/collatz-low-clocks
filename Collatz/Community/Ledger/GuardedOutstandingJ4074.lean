set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4074.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4074, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4074 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4074.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4074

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










/-- Cell 0 at j = 4074: u = 0 + 4074*2 = 8148, B = 4693330, arrivals 135/135. -/
theorem cell0_arrivals :
    iter 135 4693330 = 1 ∧ iter 135 42239969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4693330 ↔ P 42239969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 14321. -/
theorem cell0_meet : iter 67 4693330 = iter 67 42239969 := by
  decide +kernel
/-- Cell 1 at j = 4074: u = 1 + 4074*4 = 16297, B = 9387154, arrivals 109/185. -/
theorem cell1_arrivals :
    iter 109 9387154 = 1 ∧ iter 185 84484385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9387154 ↔ P 84484385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 9387154 = iter 184 84484385 := by
  decide +kernel
/-- Cell 2 at j = 4074: u = 7 + 4074*8 = 32599, B = 18777106, arrivals 110/137. -/
theorem cell2_arrivals :
    iter 110 18777106 = 1 ∧ iter 137 168993953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18777106 ↔ P 168993953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18777106 ≠ iter k 168993953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4074: u = 11 + 4074*16 = 65195, B = 37552402, arrivals 119/122. -/
theorem cell3_arrivals :
    iter 119 37552402 = 1 ∧ iter 122 337971617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37552402 ↔ P 337971617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37552402 ≠ iter k 337971617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4074: u = 19 + 4074*32 = 130387, B = 75102994, arrivals 150/169. -/
theorem cell4_arrivals :
    iter 150 75102994 = 1 ∧ iter 169 675926945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75102994 ↔ P 675926945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75102994 ≠ iter k 675926945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4074: u = 3 + 4074*64 = 260739, B = 150185746, arrivals 78/94. -/
theorem cell5_arrivals :
    iter 78 150185746 = 1 ∧ iter 94 1351671713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150185746 ↔ P 1351671713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 2. -/
theorem cell5_meet : iter 93 150185746 = iter 93 1351671713 := by
  decide +kernel
/-- Cell 6 at j = 4074: u = 99 + 4074*128 = 521571, B = 300424978, arrivals 236/152. -/
theorem cell6_arrivals :
    iter 236 300424978 = 1 ∧ iter 152 2703824801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300424978 ↔ P 2703824801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 235, value 2. -/
theorem cell6_meet : iter 235 300424978 = iter 235 2703824801 := by
  decide +kernel
/-- Cell 7 at j = 4074: u = 35 + 4074*256 = 1042979, B = 600755986, arrivals 172/96. -/
theorem cell7_arrivals :
    iter 172 600755986 = 1 ∧ iter 96 5406803873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600755986 ↔ P 5406803873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 600755986 = iter 171 5406803873 := by
  decide +kernel
/-- Cell 8 at j = 4074: u = 419 + 4074*512 = 2086307, B = 1201712914, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1201712914 = 1 ∧ iter 127 10815416225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201712914 ↔ P 10815416225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 304527053. -/
theorem cell8_meet : iter 21 1201712914 = iter 21 10815416225 := by
  decide +kernel
/-- Cell 9 at j = 4074: u = 675 + 4074*1024 = 4172451, B = 2403331858, arrivals 155/163. -/
theorem cell9_arrivals :
    iter 155 2403331858 = 1 ∧ iter 163 21629986721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2403331858 ↔ P 21629986721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2403331858 = iter 162 21629986721 := by
  decide +kernel
/-- Cell 10 at j = 4074: u = 163 + 4074*2048 = 8343715, B = 4805979922, arrivals 145/221. -/
theorem cell10_arrivals :
    iter 145 4805979922 = 1 ∧ iter 221 43253819297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4805979922 ↔ P 43253819297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 4805979922 = iter 220 43253819297 := by
  decide +kernel
/-- Cell 11 at j = 4074: u = 1187 + 4074*4096 = 16688291, B = 9612455698, arrivals 176/195. -/
theorem cell11_arrivals :
    iter 176 9612455698 = 1 ∧ iter 195 86512101281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9612455698 ↔ P 86512101281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9612455698 ≠ iter k 86512101281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4074: u = 7331 + 4074*8192 = 33381539, B = 19227766546, arrivals 147/185. -/
theorem cell12_arrivals :
    iter 147 19227766546 = 1 ∧ iter 185 173049898913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19227766546 ↔ P 173049898913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 19227766546 = iter 184 173049898913 := by
  decide +kernel
/-- Cell 13 at j = 4074: u = 3235 + 4074*16384 = 66751651, B = 38448951058, arrivals 129/213. -/
theorem cell13_arrivals :
    iter 129 38448951058 = 1 ∧ iter 213 346040559521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38448951058 ↔ P 346040559521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 38448951058 = iter 212 346040559521 := by
  decide +kernel
/-- Cell 14 at j = 4074: u = 11427 + 4074*32768 = 133508259, B = 76900757266, arrivals 149/290. -/
theorem cell14_arrivals :
    iter 149 76900757266 = 1 ∧ iter 290 692106815393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76900757266 ↔ P 692106815393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76900757266 ≠ iter k 692106815393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4074: u = 27811 + 4074*131072 = 534015139, B = 307592720146, arrivals 105/292. -/
theorem cell16_arrivals :
    iter 105 307592720146 = 1 ∧ iter 292 2768334481313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307592720146 ↔ P 2768334481313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 307592720146 ≠ iter k 2768334481313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4074: u = 224419 + 4074*262144 = 1068199075, B = 615282667282, arrivals 152/274. -/
theorem cell17_arrivals :
    iter 152 615282667282 = 1 ∧ iter 274 5537544005537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615282667282 ↔ P 5537544005537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 615282667282 = iter 273 5537544005537 := by
  decide +kernel
/-- Cell 18 at j = 4074: u = 93347 + 4074*524288 = 2136042659, B = 1230360571666, arrivals 218/294. -/
theorem cell18_arrivals :
    iter 218 1230360571666 = 1 ∧ iter 294 11073245144993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230360571666 ↔ P 11073245144993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 293, value 2. -/
theorem cell18_meet : iter 293 1230360571666 = iter 293 11073245144993 := by
  decide +kernel
/-- Cell 28 at j = 4074: u = 409824419 + 4074*452984832 = 1845870029987, B = 1063221137272594, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 1063221137272594 = 1 ∧ iter 196 9568990235453345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063221137272594 ↔ P 9568990235453345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 114, value 26791337. -/
theorem cell28_meet : iter 114 1063221137272594 = iter 114 9568990235453345 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4074: [2, 3, 4, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18777106 ≠ iter k 168993953 ∧
    iter k 37552402 ≠ iter k 337971617 ∧
    iter k 75102994 ≠ iter k 675926945 ∧
    iter k 9612455698 ≠ iter k 86512101281 ∧
    iter k 76900757266 ≠ iter k 692106815393 ∧
    iter k 307592720146 ≠ iter k 2768334481313 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4074
