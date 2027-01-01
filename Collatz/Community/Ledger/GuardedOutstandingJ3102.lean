set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3102.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3102, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3102 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3102.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3102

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










/-- Cell 0 at j = 3102: u = 0 + 3102*2 = 6204, B = 3573586, arrivals 125/95. -/
theorem cell0_arrivals :
    iter 125 3573586 = 1 ∧ iter 95 32162273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3573586 ↔ P 32162273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3573586 = iter 124 32162273 := by
  decide +kernel
/-- Cell 1 at j = 3102: u = 1 + 3102*4 = 12409, B = 7147666, arrivals 172/172. -/
theorem cell1_arrivals :
    iter 172 7147666 = 1 ∧ iter 172 64328993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7147666 ↔ P 64328993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 509429. -/
theorem cell1_meet : iter 26 7147666 = iter 26 64328993 := by
  decide +kernel
/-- Cell 2 at j = 3102: u = 7 + 3102*8 = 24823, B = 14298130, arrivals 116/181. -/
theorem cell2_arrivals :
    iter 116 14298130 = 1 ∧ iter 181 128683169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14298130 ↔ P 128683169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14298130 ≠ iter k 128683169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3102: u = 11 + 3102*16 = 49643, B = 28594450, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 28594450 = 1 ∧ iter 174 257350049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28594450 ↔ P 257350049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 429887. -/
theorem cell3_meet : iter 33 28594450 = iter 33 257350049 := by
  decide +kernel
/-- Cell 4 at j = 3102: u = 19 + 3102*32 = 99283, B = 57187090, arrivals 156/129. -/
theorem cell4_arrivals :
    iter 156 57187090 = 1 ∧ iter 129 514683809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57187090 ↔ P 514683809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57187090 ≠ iter k 514683809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3102: u = 3 + 3102*64 = 198531, B = 114353938, arrivals 103/233. -/
theorem cell5_arrivals :
    iter 103 114353938 = 1 ∧ iter 233 1029185441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114353938 ↔ P 1029185441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 232, value 2. -/
theorem cell5_meet : iter 232 114353938 = iter 232 1029185441 := by
  decide +kernel
/-- Cell 6 at j = 3102: u = 99 + 3102*128 = 397155, B = 228761362, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 228761362 = 1 ∧ iter 158 2058852257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228761362 ↔ P 2058852257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 24456350. -/
theorem cell6_meet : iter 27 228761362 = iter 27 2058852257 := by
  decide +kernel
/-- Cell 7 at j = 3102: u = 35 + 3102*256 = 794147, B = 457428754, arrivals 124/159. -/
theorem cell7_arrivals :
    iter 124 457428754 = 1 ∧ iter 159 4116858785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457428754 ↔ P 4116858785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 457428754 ≠ iter k 4116858785 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3102: u = 419 + 3102*512 = 1588643, B = 915058450, arrivals 217/217. -/
theorem cell8_arrivals :
    iter 217 915058450 = 1 ∧ iter 217 8235526049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915058450 ↔ P 8235526049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 103060316. -/
theorem cell8_meet : iter 19 915058450 = iter 19 8235526049 := by
  decide +kernel
/-- Cell 9 at j = 3102: u = 675 + 3102*1024 = 3177123, B = 1830022930, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1830022930 = 1 ∧ iter 180 16470206369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1830022930 ↔ P 16470206369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 20. -/
theorem cell9_meet : iter 174 1830022930 = iter 174 16470206369 := by
  decide +kernel
/-- Cell 10 at j = 3102: u = 163 + 3102*2048 = 6353059, B = 3659362066, arrivals 108/124. -/
theorem cell10_arrivals :
    iter 108 3659362066 = 1 ∧ iter 124 32934258593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3659362066 ↔ P 32934258593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 3659362066 = iter 123 32934258593 := by
  decide +kernel
/-- Cell 11 at j = 3102: u = 1187 + 3102*4096 = 12706979, B = 7319219986, arrivals 125/136. -/
theorem cell11_arrivals :
    iter 125 7319219986 = 1 ∧ iter 136 65872979873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7319219986 ↔ P 65872979873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7319219986 ≠ iter k 65872979873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3102: u = 7331 + 3102*8192 = 25418915, B = 14641295122, arrivals 126/183. -/
theorem cell12_arrivals :
    iter 126 14641295122 = 1 ∧ iter 183 131771656097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14641295122 ↔ P 131771656097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14641295122 ≠ iter k 131771656097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3102: u = 3235 + 3102*16384 = 50826403, B = 29276008210, arrivals 127/184. -/
theorem cell13_arrivals :
    iter 127 29276008210 = 1 ∧ iter 184 263484073889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29276008210 ↔ P 263484073889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29276008210 ≠ iter k 263484073889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3102: u = 11427 + 3102*32768 = 101657763, B = 58554871570, arrivals 166/242. -/
theorem cell14_arrivals :
    iter 166 58554871570 = 1 ∧ iter 242 526993844129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58554871570 ↔ P 526993844129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 58554871570 = iter 241 526993844129 := by
  decide +kernel
/-- Cell 16 at j = 3102: u = 27811 + 3102*131072 = 406613155, B = 234209177362, arrivals 168/179. -/
theorem cell16_arrivals :
    iter 168 234209177362 = 1 ∧ iter 179 2107882596257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234209177362 ↔ P 2107882596257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 234209177362 ≠ iter k 2107882596257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3102: u = 224419 + 3102*262144 = 813395107, B = 468515581714, arrivals 188/131. -/
theorem cell17_arrivals :
    iter 188 468515581714 = 1 ∧ iter 131 4216640235425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468515581714 ↔ P 4216640235425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 468515581714 ≠ iter k 4216640235425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3102: u = 93347 + 3102*524288 = 1626434723, B = 936826400530, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 936826400530 = 1 ∧ iter 170 8431437604769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936826400530 ↔ P 8431437604769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 533. -/
theorem cell18_meet : iter 148 936826400530 = iter 148 8431437604769 := by
  decide +kernel
/-- Cell 28 at j = 3102: u = 409824419 + 3102*452984832 = 1405568773283, B = 809607613411090, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 809607613411090 = 1 ∧ iter 251 7286468520699809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809607613411090 ↔ P 7286468520699809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 159, value 54587. -/
theorem cell28_meet : iter 159 809607613411090 = iter 159 7286468520699809 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3102: [2, 4, 7, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14298130 ≠ iter k 128683169 ∧
    iter k 57187090 ≠ iter k 514683809 ∧
    iter k 457428754 ≠ iter k 4116858785 ∧
    iter k 7319219986 ≠ iter k 65872979873 ∧
    iter k 14641295122 ≠ iter k 131771656097 ∧
    iter k 29276008210 ≠ iter k 263484073889 ∧
    iter k 234209177362 ≠ iter k 2107882596257 ∧
    iter k 468515581714 ≠ iter k 4216640235425 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3102
