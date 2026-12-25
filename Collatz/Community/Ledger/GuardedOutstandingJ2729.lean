set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2729.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2729, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2729 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2729.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2729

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










/-- Cell 0 at j = 2729: u = 0 + 2729*2 = 5458, B = 3143890, arrivals 128/155. -/
theorem cell0_arrivals :
    iter 128 3143890 = 1 ∧ iter 155 28295009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3143890 ↔ P 28295009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3143890 ≠ iter k 28295009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2729: u = 1 + 2729*4 = 10917, B = 6288274, arrivals 129/175. -/
theorem cell1_arrivals :
    iter 129 6288274 = 1 ∧ iter 175 56594465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6288274 ↔ P 56594465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6288274 = iter 174 56594465 := by
  decide +kernel
/-- Cell 2 at j = 2729: u = 7 + 2729*8 = 21839, B = 12579346, arrivals 57/157. -/
theorem cell2_arrivals :
    iter 57 12579346 = 1 ∧ iter 157 113214113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12579346 ↔ P 113214113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 12579346 = iter 156 113214113 := by
  decide +kernel
/-- Cell 3 at j = 2729: u = 11 + 2729*16 = 43675, B = 25156882, arrivals 120/177. -/
theorem cell3_arrivals :
    iter 120 25156882 = 1 ∧ iter 177 226411937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25156882 ↔ P 226411937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25156882 ≠ iter k 226411937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2729: u = 19 + 2729*32 = 87347, B = 50311954, arrivals 178/94. -/
theorem cell4_arrivals :
    iter 178 50311954 = 1 ∧ iter 94 452807585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50311954 ↔ P 452807585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 50311954 = iter 177 452807585 := by
  decide +kernel
/-- Cell 5 at j = 2729: u = 3 + 2729*64 = 174659, B = 100603666, arrivals 198/122. -/
theorem cell5_arrivals :
    iter 198 100603666 = 1 ∧ iter 122 905432993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100603666 ↔ P 905432993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 100603666 = iter 197 905432993 := by
  decide +kernel
/-- Cell 6 at j = 2729: u = 99 + 2729*128 = 349411, B = 201260818, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 201260818 = 1 ∧ iter 161 1811347361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201260818 ↔ P 1811347361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 51001670. -/
theorem cell6_meet : iter 21 201260818 = iter 21 1811347361 := by
  decide +kernel
/-- Cell 7 at j = 2729: u = 35 + 2729*256 = 698659, B = 402427666, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 402427666 = 1 ∧ iter 200 3621848993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402427666 ↔ P 3621848993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 60432311. -/
theorem cell7_meet : iter 17 402427666 = iter 17 3621848993 := by
  decide +kernel
/-- Cell 8 at j = 2729: u = 419 + 2729*512 = 1397667, B = 805056274, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 805056274 = 1 ∧ iter 182 7245506465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805056274 ↔ P 7245506465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 45335549. -/
theorem cell8_meet : iter 20 805056274 = iter 20 7245506465 := by
  decide +kernel
/-- Cell 9 at j = 2729: u = 675 + 2729*1024 = 2795171, B = 1610018578, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1610018578 = 1 ∧ iter 145 14490167201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1610018578 ↔ P 14490167201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 45332903. -/
theorem cell9_meet : iter 21 1610018578 = iter 21 14490167201 := by
  decide +kernel
/-- Cell 10 at j = 2729: u = 163 + 2729*2048 = 5589155, B = 3219353362, arrivals 249/127. -/
theorem cell10_arrivals :
    iter 249 3219353362 = 1 ∧ iter 127 28974180257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3219353362 ↔ P 28974180257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3219353362 = iter 248 28974180257 := by
  decide +kernel
/-- Cell 11 at j = 2729: u = 1187 + 2729*4096 = 11179171, B = 6439202578, arrivals 128/242. -/
theorem cell11_arrivals :
    iter 128 6439202578 = 1 ∧ iter 242 57952823201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6439202578 ↔ P 57952823201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 6439202578 = iter 241 57952823201 := by
  decide +kernel
/-- Cell 12 at j = 2729: u = 7331 + 2729*8192 = 22363299, B = 12881260306, arrivals 186/129. -/
theorem cell12_arrivals :
    iter 186 12881260306 = 1 ∧ iter 129 115931342753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12881260306 ↔ P 115931342753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12881260306 ≠ iter k 115931342753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2729: u = 3235 + 2729*16384 = 44715171, B = 25755938578, arrivals 206/401. -/
theorem cell13_arrivals :
    iter 206 25755938578 = 1 ∧ iter 401 231803447201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25755938578 ↔ P 231803447201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25755938578 ≠ iter k 231803447201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2729: u = 11427 + 2729*32768 = 89435299, B = 51514732306, arrivals 169/104. -/
theorem cell14_arrivals :
    iter 169 51514732306 = 1 ∧ iter 104 463632590753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51514732306 ↔ P 463632590753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51514732306 ≠ iter k 463632590753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2729: u = 27811 + 2729*131072 = 357723299, B = 206048620306, arrivals 106/106. -/
theorem cell16_arrivals :
    iter 106 206048620306 = 1 ∧ iter 106 1854437582753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206048620306 ↔ P 1854437582753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 151427. -/
theorem cell16_meet : iter 60 206048620306 = iter 60 1854437582753 := by
  decide +kernel
/-- Cell 17 at j = 2729: u = 224419 + 2729*262144 = 715615395, B = 412194467602, arrivals 126/191. -/
theorem cell17_arrivals :
    iter 126 412194467602 = 1 ∧ iter 191 3709750208417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412194467602 ↔ P 3709750208417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 412194467602 ≠ iter k 3709750208417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2729: u = 93347 + 2729*524288 = 1430875299, B = 824184172306, arrivals 165/211. -/
theorem cell18_arrivals :
    iter 165 824184172306 = 1 ∧ iter 211 7417657550753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824184172306 ↔ P 7417657550753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 824184172306 = iter 210 7417657550753 := by
  decide +kernel
/-- Cell 28 at j = 2729: u = 409824419 + 2729*452984832 = 1236605430947, B = 712284728225554, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 712284728225554 = 1 ∧ iter 197 6410562554029985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712284728225554 ↔ P 6410562554029985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 223091934230. -/
theorem cell28_meet : iter 37 712284728225554 = iter 37 6410562554029985 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2729: [0, 3, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3143890 ≠ iter k 28295009 ∧
    iter k 25156882 ≠ iter k 226411937 ∧
    iter k 12881260306 ≠ iter k 115931342753 ∧
    iter k 25755938578 ≠ iter k 231803447201 ∧
    iter k 51514732306 ≠ iter k 463632590753 ∧
    iter k 412194467602 ≠ iter k 3709750208417 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2729
