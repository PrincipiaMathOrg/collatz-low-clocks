set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 476.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 476, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 476 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 476.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ476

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










/-- Cell 0 at j = 476: u = 0 + 476*2 = 952, B = 548434, arrivals 78/97. -/
theorem cell0_arrivals :
    iter 78 548434 = 1 ∧ iter 97 4935905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548434 ↔ P 4935905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 548434 ≠ iter k 4935905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 476: u = 1 + 476*4 = 1905, B = 1097362, arrivals 63/79. -/
theorem cell1_arrivals :
    iter 63 1097362 = 1 ∧ iter 79 9876257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097362 ↔ P 9876257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 1097362 = iter 78 9876257 := by
  decide +kernel
/-- Cell 2 at j = 476: u = 7 + 476*8 = 3815, B = 2197522, arrivals 99/126. -/
theorem cell2_arrivals :
    iter 99 2197522 = 1 ∧ iter 126 19777697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2197522 ↔ P 19777697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2197522 ≠ iter k 19777697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 476: u = 11 + 476*16 = 7627, B = 4393234, arrivals 100/138. -/
theorem cell3_arrivals :
    iter 100 4393234 = 1 ∧ iter 138 39539105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4393234 ↔ P 39539105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 4393234 = iter 137 39539105 := by
  decide +kernel
/-- Cell 4 at j = 476: u = 19 + 476*32 = 15251, B = 8784658, arrivals 120/85. -/
theorem cell4_arrivals :
    iter 120 8784658 = 1 ∧ iter 85 79061921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8784658 ↔ P 79061921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8784658 ≠ iter k 79061921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 476: u = 3 + 476*64 = 30467, B = 17549074, arrivals 140/121. -/
theorem cell5_arrivals :
    iter 140 17549074 = 1 ∧ iter 121 157941665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17549074 ↔ P 157941665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17549074 ≠ iter k 157941665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 476: u = 99 + 476*128 = 61027, B = 35151634, arrivals 103/133. -/
theorem cell6_arrivals :
    iter 103 35151634 = 1 ∧ iter 133 316364705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35151634 ↔ P 316364705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 35151634 = iter 132 316364705 := by
  decide +kernel
/-- Cell 7 at j = 476: u = 35 + 476*256 = 121891, B = 70209298, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 70209298 = 1 ∧ iter 85 631883681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70209298 ↔ P 631883681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7028858. -/
theorem cell7_meet : iter 16 70209298 = iter 16 631883681 := by
  decide +kernel
/-- Cell 8 at j = 476: u = 419 + 476*512 = 244131, B = 140619538, arrivals 132/162. -/
theorem cell8_arrivals :
    iter 132 140619538 = 1 ∧ iter 162 1265575841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140619538 ↔ P 1265575841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 140619538 = iter 161 1265575841 := by
  decide +kernel
/-- Cell 9 at j = 476: u = 675 + 476*1024 = 488099, B = 281145106, arrivals 90/152. -/
theorem cell9_arrivals :
    iter 90 281145106 = 1 ∧ iter 152 2530305953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281145106 ↔ P 2530305953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 281145106 = iter 151 2530305953 := by
  decide +kernel
/-- Cell 10 at j = 476: u = 163 + 476*2048 = 975011, B = 561606418, arrivals 145/183. -/
theorem cell10_arrivals :
    iter 145 561606418 = 1 ∧ iter 183 5054457761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561606418 ↔ P 5054457761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 561606418 = iter 182 5054457761 := by
  decide +kernel
/-- Cell 11 at j = 476: u = 1187 + 476*4096 = 1950883, B = 1123708690, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 1123708690 = 1 ∧ iter 108 10113378209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123708690 ↔ P 10113378209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 236. -/
theorem cell11_meet : iter 84 1123708690 = iter 84 10113378209 := by
  decide +kernel
/-- Cell 12 at j = 476: u = 7331 + 476*8192 = 3906723, B = 2250272530, arrivals 109/185. -/
theorem cell12_arrivals :
    iter 109 2250272530 = 1 ∧ iter 185 20252452769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2250272530 ↔ P 20252452769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 2250272530 = iter 184 20252452769 := by
  decide +kernel
/-- Cell 13 at j = 476: u = 3235 + 476*16384 = 7802019, B = 4493963026, arrivals 156/221. -/
theorem cell13_arrivals :
    iter 156 4493963026 = 1 ∧ iter 221 40445667233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4493963026 ↔ P 40445667233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4493963026 ≠ iter k 40445667233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 476: u = 11427 + 476*32768 = 15608995, B = 8990781202, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 8990781202 = 1 ∧ iter 125 80917030817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8990781202 ↔ P 80917030817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 128. -/
theorem cell14_meet : iter 118 8990781202 = iter 118 80917030817 := by
  decide +kernel
/-- Cell 16 at j = 476: u = 27811 + 476*131072 = 62418083, B = 35952815890, arrivals 113/159. -/
theorem cell16_arrivals :
    iter 113 35952815890 = 1 ∧ iter 159 323575343009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35952815890 ↔ P 323575343009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 35952815890 = iter 158 323575343009 := by
  decide +kernel
/-- Cell 17 at j = 476: u = 224419 + 476*262144 = 125004963, B = 72002858770, arrivals 79/160. -/
theorem cell17_arrivals :
    iter 79 72002858770 = 1 ∧ iter 160 648025728929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72002858770 ↔ P 648025728929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 72002858770 ≠ iter k 648025728929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 476: u = 93347 + 476*524288 = 249654435, B = 143800954642, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 143800954642 = 1 ∧ iter 134 1294208591777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143800954642 ↔ P 1294208591777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 101, value 13574. -/
theorem cell18_meet : iter 101 143800954642 = iter 101 1294208591777 := by
  decide +kernel
/-- Cell 28 at j = 476: u = 409824419 + 476*452984832 = 216030604451, B = 124433628163858, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 124433628163858 = 1 ∧ iter 231 1119902653474721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124433628163858 ↔ P 1119902653474721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 169, value 17921. -/
theorem cell28_meet : iter 169 124433628163858 = iter 169 1119902653474721 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 476: [0, 2, 4, 5, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 548434 ≠ iter k 4935905 ∧
    iter k 2197522 ≠ iter k 19777697 ∧
    iter k 8784658 ≠ iter k 79061921 ∧
    iter k 17549074 ≠ iter k 157941665 ∧
    iter k 4493963026 ≠ iter k 40445667233 ∧
    iter k 72002858770 ≠ iter k 648025728929 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ476
