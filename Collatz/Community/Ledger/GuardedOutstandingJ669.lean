set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 669.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 669, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 669 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 669.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ669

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










/-- Cell 0 at j = 669: u = 0 + 669*2 = 1338, B = 770770, arrivals 118/72. -/
theorem cell0_arrivals :
    iter 118 770770 = 1 ∧ iter 72 6936929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770770 ↔ P 6936929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 770770 = iter 117 6936929 := by
  decide +kernel
/-- Cell 1 at j = 669: u = 1 + 669*4 = 2677, B = 1542034, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 1542034 = 1 ∧ iter 92 13878305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1542034 ↔ P 13878305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 497. -/
theorem cell1_meet : iter 75 1542034 = iter 75 13878305 := by
  decide +kernel
/-- Cell 2 at j = 669: u = 7 + 669*8 = 5359, B = 3086866, arrivals 147/109. -/
theorem cell2_arrivals :
    iter 147 3086866 = 1 ∧ iter 109 27781793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3086866 ↔ P 27781793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 3086866 = iter 146 27781793 := by
  decide +kernel
/-- Cell 3 at j = 669: u = 11 + 669*16 = 10715, B = 6171922, arrivals 167/110. -/
theorem cell3_arrivals :
    iter 167 6171922 = 1 ∧ iter 110 55547297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6171922 ↔ P 55547297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6171922 ≠ iter k 55547297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 669: u = 19 + 669*32 = 21427, B = 12342034, arrivals 111/149. -/
theorem cell4_arrivals :
    iter 111 12342034 = 1 ∧ iter 149 111078305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12342034 ↔ P 111078305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 12342034 = iter 148 111078305 := by
  decide +kernel
/-- Cell 5 at j = 669: u = 3 + 669*64 = 42819, B = 24663826, arrivals 93/123. -/
theorem cell5_arrivals :
    iter 93 24663826 = 1 ∧ iter 123 221974433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24663826 ↔ P 221974433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 122, value 2. -/
theorem cell5_meet : iter 122 24663826 = iter 122 221974433 := by
  decide +kernel
/-- Cell 6 at j = 669: u = 99 + 669*128 = 85731, B = 49381138, arrivals 235/113. -/
theorem cell6_arrivals :
    iter 235 49381138 = 1 ∧ iter 113 444430241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49381138 ↔ P 444430241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 234, value 2. -/
theorem cell6_meet : iter 234 49381138 = iter 234 444430241 := by
  decide +kernel
/-- Cell 7 at j = 669: u = 35 + 669*256 = 171299, B = 98668306, arrivals 79/144. -/
theorem cell7_arrivals :
    iter 79 98668306 = 1 ∧ iter 144 888014753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98668306 ↔ P 888014753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 98668306 ≠ iter k 888014753 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 669: u = 419 + 669*512 = 342947, B = 197537554, arrivals 96/153. -/
theorem cell8_arrivals :
    iter 96 197537554 = 1 ∧ iter 153 1777837985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197537554 ↔ P 1777837985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 197537554 ≠ iter k 1777837985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 669: u = 675 + 669*1024 = 685731, B = 394981138, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 394981138 = 1 ∧ iter 116 3554830241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394981138 ↔ P 3554830241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 1759439. -/
theorem cell9_meet : iter 30 394981138 = iter 30 3554830241 := by
  decide +kernel
/-- Cell 10 at j = 669: u = 163 + 669*2048 = 1370275, B = 789278482, arrivals 128/117. -/
theorem cell10_arrivals :
    iter 128 789278482 = 1 ∧ iter 117 7103506337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789278482 ↔ P 7103506337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 789278482 ≠ iter k 7103506337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 669: u = 1187 + 669*4096 = 2741411, B = 1579052818, arrivals 132/102. -/
theorem cell11_arrivals :
    iter 132 1579052818 = 1 ∧ iter 102 14211475361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1579052818 ↔ P 14211475361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 1579052818 = iter 131 14211475361 := by
  decide +kernel
/-- Cell 12 at j = 669: u = 7331 + 669*8192 = 5487779, B = 3160960786, arrivals 100/241. -/
theorem cell12_arrivals :
    iter 100 3160960786 = 1 ∧ iter 241 28448647073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3160960786 ↔ P 28448647073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3160960786 ≠ iter k 28448647073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 669: u = 3235 + 669*16384 = 10964131, B = 6315339538, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 6315339538 = 1 ∧ iter 177 56838055841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6315339538 ↔ P 56838055841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 35604056. -/
theorem cell13_meet : iter 36 6315339538 = iter 36 56838055841 := by
  decide +kernel
/-- Cell 14 at j = 669: u = 11427 + 669*32768 = 21933219, B = 12633534226, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 12633534226 = 1 ∧ iter 205 113701808033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12633534226 ↔ P 113701808033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 5420810. -/
theorem cell14_meet : iter 73 12633534226 = iter 73 113701808033 := by
  decide +kernel
/-- Cell 16 at j = 669: u = 27811 + 669*131072 = 87714979, B = 50523827986, arrivals 107/245. -/
theorem cell16_arrivals :
    iter 107 50523827986 = 1 ∧ iter 245 454714451873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50523827986 ↔ P 454714451873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 244, value 2. -/
theorem cell16_meet : iter 244 50523827986 = iter 244 454714451873 := by
  decide +kernel
/-- Cell 17 at j = 669: u = 224419 + 669*262144 = 175598755, B = 101144882962, arrivals 89/238. -/
theorem cell17_arrivals :
    iter 89 101144882962 = 1 ∧ iter 238 910303946657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101144882962 ↔ P 910303946657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 101144882962 ≠ iter k 910303946657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 669: u = 93347 + 669*524288 = 350842019, B = 202085003026, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 202085003026 = 1 ∧ iter 182 1818765027233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202085003026 ↔ P 1818765027233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 4466. -/
theorem cell18_meet : iter 92 202085003026 = iter 92 1818765027233 := by
  decide +kernel
/-- Cell 28 at j = 669: u = 409824419 + 669*452984832 = 303456677027, B = 174791045967634, arrivals 298/214. -/
theorem cell28_arrivals :
    iter 298 174791045967634 = 1 ∧ iter 214 1573119413708705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174791045967634 ↔ P 1573119413708705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 174791045967634 = iter 297 1573119413708705 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 669: [3, 7, 8, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6171922 ≠ iter k 55547297 ∧
    iter k 98668306 ≠ iter k 888014753 ∧
    iter k 197537554 ≠ iter k 1777837985 ∧
    iter k 789278482 ≠ iter k 7103506337 ∧
    iter k 3160960786 ≠ iter k 28448647073 ∧
    iter k 101144882962 ≠ iter k 910303946657 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ669
