set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1449.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1449, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1449 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1449.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1449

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










/-- Cell 0 at j = 1449: u = 0 + 1449*2 = 2898, B = 1669330, arrivals 78/162. -/
theorem cell0_arrivals :
    iter 78 1669330 = 1 ∧ iter 162 15023969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1669330 ↔ P 15023969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 1669330 = iter 161 15023969 := by
  decide +kernel
/-- Cell 1 at j = 1449: u = 1 + 1449*4 = 5797, B = 3339154, arrivals 117/117. -/
theorem cell1_arrivals :
    iter 117 3339154 = 1 ∧ iter 117 30052385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3339154 ↔ P 30052385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 56477. -/
theorem cell1_meet : iter 36 3339154 = iter 36 30052385 := by
  decide +kernel
/-- Cell 2 at j = 1449: u = 7 + 1449*8 = 11599, B = 6681106, arrivals 64/94. -/
theorem cell2_arrivals :
    iter 64 6681106 = 1 ∧ iter 94 60129953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6681106 ↔ P 60129953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 6681106 = iter 93 60129953 := by
  decide +kernel
/-- Cell 3 at j = 1449: u = 11 + 1449*16 = 23195, B = 13360402, arrivals 127/111. -/
theorem cell3_arrivals :
    iter 127 13360402 = 1 ∧ iter 111 120243617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13360402 ↔ P 120243617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 13360402 = iter 126 120243617 := by
  decide +kernel
/-- Cell 4 at j = 1449: u = 19 + 1449*32 = 46387, B = 26718994, arrivals 128/128. -/
theorem cell4_arrivals :
    iter 128 26718994 = 1 ∧ iter 128 240470945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26718994 ↔ P 240470945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 33932. -/
theorem cell4_meet : iter 54 26718994 = iter 54 240470945 := by
  decide +kernel
/-- Cell 5 at j = 1449: u = 3 + 1449*64 = 92739, B = 53417746, arrivals 194/113. -/
theorem cell5_arrivals :
    iter 194 53417746 = 1 ∧ iter 113 480759713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53417746 ↔ P 480759713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53417746 ≠ iter k 480759713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1449: u = 99 + 1449*128 = 185571, B = 106888978, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 106888978 = 1 ∧ iter 122 962000801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106888978 ↔ P 962000801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 27086825. -/
theorem cell6_meet : iter 21 106888978 = iter 21 962000801 := by
  decide +kernel
/-- Cell 7 at j = 1449: u = 35 + 1449*256 = 370979, B = 213683986, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 213683986 = 1 ∧ iter 115 1923155873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213683986 ↔ P 1923155873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 32088791. -/
theorem cell7_meet : iter 17 213683986 = iter 17 1923155873 := by
  decide +kernel
/-- Cell 8 at j = 1449: u = 419 + 1449*512 = 742307, B = 427568914, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 427568914 = 1 ∧ iter 116 3848120225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427568914 ↔ P 3848120225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 24077909. -/
theorem cell8_meet : iter 20 427568914 = iter 20 3848120225 := by
  decide +kernel
/-- Cell 9 at j = 1449: u = 675 + 1449*1024 = 1484451, B = 855043858, arrivals 228/228. -/
theorem cell9_arrivals :
    iter 228 855043858 = 1 ∧ iter 228 7695394721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855043858 ↔ P 7695394721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 24075263. -/
theorem cell9_meet : iter 21 855043858 = iter 21 7695394721 := by
  decide +kernel
/-- Cell 10 at j = 1449: u = 163 + 1449*2048 = 2967715, B = 1709403922, arrivals 118/172. -/
theorem cell10_arrivals :
    iter 118 1709403922 = 1 ∧ iter 172 15384635297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1709403922 ↔ P 15384635297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1709403922 = iter 171 15384635297 := by
  decide +kernel
/-- Cell 11 at j = 1449: u = 1187 + 1449*4096 = 5936291, B = 3419303698, arrivals 135/135. -/
theorem cell11_arrivals :
    iter 135 3419303698 = 1 ∧ iter 135 30773733281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3419303698 ↔ P 30773733281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 40616651. -/
theorem cell11_meet : iter 27 3419303698 = iter 27 30773733281 := by
  decide +kernel
/-- Cell 12 at j = 1449: u = 7331 + 1449*8192 = 11877539, B = 6841462546, arrivals 104/104. -/
theorem cell12_arrivals :
    iter 104 6841462546 = 1 ∧ iter 104 61573162913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6841462546 ↔ P 61573162913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 1716167. -/
theorem cell12_meet : iter 50 6841462546 = iter 50 61573162913 := by
  decide +kernel
/-- Cell 13 at j = 1449: u = 3235 + 1449*16384 = 23743651, B = 13676343058, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 13676343058 = 1 ∧ iter 137 123087087521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13676343058 ↔ P 123087087521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 3827. -/
theorem cell13_meet : iter 82 13676343058 = iter 82 123087087521 := by
  decide +kernel
/-- Cell 14 at j = 1449: u = 11427 + 1449*32768 = 47492259, B = 27355541266, arrivals 222/130. -/
theorem cell14_arrivals :
    iter 222 27355541266 = 1 ∧ iter 130 246199871393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27355541266 ↔ P 246199871393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 27355541266 = iter 221 246199871393 := by
  decide +kernel
/-- Cell 16 at j = 1449: u = 27811 + 1449*131072 = 189951139, B = 109411856146, arrivals 108/159. -/
theorem cell16_arrivals :
    iter 108 109411856146 = 1 ∧ iter 159 984706705313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109411856146 ↔ P 984706705313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 109411856146 ≠ iter k 984706705313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1449: u = 224419 + 1449*262144 = 380071075, B = 218920939282, arrivals 109/133. -/
theorem cell17_arrivals :
    iter 109 218920939282 = 1 ∧ iter 133 1970288453537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218920939282 ↔ P 1970288453537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 218920939282 = iter 132 1970288453537 := by
  decide +kernel
/-- Cell 18 at j = 1449: u = 93347 + 1449*524288 = 759786659, B = 437637115666, arrivals 207/164. -/
theorem cell18_arrivals :
    iter 207 437637115666 = 1 ∧ iter 164 3938734040993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437637115666 ↔ P 3938734040993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 437637115666 ≠ iter k 3938734040993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1449: u = 409824419 + 1449*452984832 = 656784845987, B = 378308071288594, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 378308071288594 = 1 ∧ iter 242 3404772641597345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378308071288594 ↔ P 3404772641597345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 118488402200. -/
theorem cell28_meet : iter 37 378308071288594 = iter 37 3404772641597345 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1449: [5, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 53417746 ≠ iter k 480759713 ∧
    iter k 109411856146 ≠ iter k 984706705313 ∧
    iter k 437637115666 ≠ iter k 3938734040993 :=
  ⟨cell5_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1449
