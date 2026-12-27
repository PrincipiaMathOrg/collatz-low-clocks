set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2937.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2937, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2937 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2937.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2937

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










/-- Cell 0 at j = 2937: u = 0 + 2937*2 = 5874, B = 3383506, arrivals 60/182. -/
theorem cell0_arrivals :
    iter 60 3383506 = 1 ∧ iter 182 30451553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3383506 ↔ P 30451553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3383506 = iter 181 30451553 := by
  decide +kernel
/-- Cell 1 at j = 2937: u = 1 + 2937*4 = 11749, B = 6767506, arrivals 75/175. -/
theorem cell1_arrivals :
    iter 75 6767506 = 1 ∧ iter 175 60907553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6767506 ↔ P 60907553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6767506 = iter 174 60907553 := by
  decide +kernel
/-- Cell 2 at j = 2937: u = 7 + 2937*8 = 23503, B = 13537810, arrivals 108/165. -/
theorem cell2_arrivals :
    iter 108 13537810 = 1 ∧ iter 165 121840289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13537810 ↔ P 121840289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13537810 ≠ iter k 121840289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2937: u = 11 + 2937*16 = 47003, B = 27073810, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 27073810 = 1 ∧ iter 166 243664289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27073810 ↔ P 243664289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 2088677. -/
theorem cell3_meet : iter 56 27073810 = iter 56 243664289 := by
  decide +kernel
/-- Cell 4 at j = 2937: u = 19 + 2937*32 = 94003, B = 54145810, arrivals 113/148. -/
theorem cell4_arrivals :
    iter 113 54145810 = 1 ∧ iter 148 487312289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54145810 ↔ P 487312289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54145810 ≠ iter k 487312289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2937: u = 3 + 2937*64 = 187971, B = 108271378, arrivals 114/149. -/
theorem cell5_arrivals :
    iter 114 108271378 = 1 ∧ iter 149 974442401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108271378 ↔ P 974442401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108271378 ≠ iter k 974442401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2937: u = 99 + 2937*128 = 376035, B = 216596242, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 216596242 = 1 ∧ iter 150 1949366177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216596242 ↔ P 1949366177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 24394592. -/
theorem cell6_meet : iter 19 216596242 = iter 19 1949366177 := by
  decide +kernel
/-- Cell 7 at j = 2937: u = 35 + 2937*256 = 751907, B = 433098514, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 433098514 = 1 ∧ iter 81 3897886625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433098514 ↔ P 3897886625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 65038133. -/
theorem cell7_meet : iter 17 433098514 = iter 17 3897886625 := by
  decide +kernel
/-- Cell 8 at j = 2937: u = 419 + 2937*512 = 1504163, B = 866397970, arrivals 152/82. -/
theorem cell8_arrivals :
    iter 152 866397970 = 1 ∧ iter 82 7797581729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866397970 ↔ P 7797581729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 866397970 = iter 151 7797581729 := by
  decide +kernel
/-- Cell 9 at j = 2937: u = 675 + 2937*1024 = 3008163, B = 1732701970, arrivals 83/137. -/
theorem cell9_arrivals :
    iter 83 1732701970 = 1 ∧ iter 137 15594317729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1732701970 ↔ P 15594317729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1732701970 = iter 136 15594317729 := by
  decide +kernel
/-- Cell 10 at j = 2937: u = 163 + 2937*2048 = 6015139, B = 3464720146, arrivals 116/257. -/
theorem cell10_arrivals :
    iter 116 3464720146 = 1 ∧ iter 257 31182481313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3464720146 ↔ P 31182481313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3464720146 ≠ iter k 31182481313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2937: u = 1187 + 2937*4096 = 12031139, B = 6929936146, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6929936146 = 1 ∧ iter 174 62369425313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6929936146 ↔ P 62369425313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 109757549. -/
theorem cell11_meet : iter 25 6929936146 = iter 25 62369425313 := by
  decide +kernel
/-- Cell 12 at j = 2937: u = 7331 + 2937*8192 = 24067235, B = 13862727442, arrivals 118/156. -/
theorem cell12_arrivals :
    iter 118 13862727442 = 1 ∧ iter 156 124764546977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13862727442 ↔ P 124764546977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 13862727442 = iter 155 124764546977 := by
  decide +kernel
/-- Cell 13 at j = 2937: u = 3235 + 2937*16384 = 48123043, B = 27718872850, arrivals 260/195. -/
theorem cell13_arrivals :
    iter 260 27718872850 = 1 ∧ iter 195 249469855649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27718872850 ↔ P 249469855649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27718872850 ≠ iter k 249469855649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2937: u = 11427 + 2937*32768 = 96251043, B = 55440600850, arrivals 307/188. -/
theorem cell14_arrivals :
    iter 307 55440600850 = 1 ∧ iter 188 498965407649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55440600850 ↔ P 498965407649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55440600850 ≠ iter k 498965407649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2937: u = 27811 + 2937*131072 = 384986275, B = 221752094482, arrivals 244/244. -/
theorem cell16_arrivals :
    iter 244 221752094482 = 1 ∧ iter 244 1995768850337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221752094482 ↔ P 1995768850337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 164631971. -/
theorem cell16_meet : iter 31 221752094482 = iter 31 1995768850337 := by
  decide +kernel
/-- Cell 17 at j = 2937: u = 224419 + 2937*262144 = 770141347, B = 443601415954, arrivals 161/91. -/
theorem cell17_arrivals :
    iter 161 443601415954 = 1 ∧ iter 91 3992412743585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443601415954 ↔ P 3992412743585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 443601415954 = iter 160 3992412743585 := by
  decide +kernel
/-- Cell 18 at j = 2937: u = 93347 + 2937*524288 = 1539927203, B = 886998069010, arrivals 92/127. -/
theorem cell18_arrivals :
    iter 92 886998069010 = 1 ∧ iter 127 7982982621089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886998069010 ↔ P 7982982621089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 886998069010 ≠ iter k 7982982621089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2937: u = 409824419 + 2937*452984832 = 1330826276003, B = 766555934977810, arrivals 216/167. -/
theorem cell28_arrivals :
    iter 216 766555934977810 = 1 ∧ iter 167 6899003414800289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766555934977810 ↔ P 6899003414800289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 766555934977810 ≠ iter k 6899003414800289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2937: [2, 4, 5, 10, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13537810 ≠ iter k 121840289 ∧
    iter k 54145810 ≠ iter k 487312289 ∧
    iter k 108271378 ≠ iter k 974442401 ∧
    iter k 3464720146 ≠ iter k 31182481313 ∧
    iter k 27718872850 ≠ iter k 249469855649 ∧
    iter k 55440600850 ≠ iter k 498965407649 ∧
    iter k 886998069010 ≠ iter k 7982982621089 ∧
    iter k 766555934977810 ≠ iter k 6899003414800289 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2937
