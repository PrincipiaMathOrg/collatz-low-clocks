set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3173.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3173, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3173 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3173.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3173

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










/-- Cell 0 at j = 3173: u = 0 + 3173*2 = 6346, B = 3655378, arrivals 98/160. -/
theorem cell0_arrivals :
    iter 98 3655378 = 1 ∧ iter 160 32898401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3655378 ↔ P 32898401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3655378 = iter 159 32898401 := by
  decide +kernel
/-- Cell 1 at j = 3173: u = 1 + 3173*4 = 12693, B = 7311250, arrivals 199/256. -/
theorem cell1_arrivals :
    iter 199 7311250 = 1 ∧ iter 256 65801249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7311250 ↔ P 65801249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7311250 ≠ iter k 65801249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3173: u = 7 + 3173*8 = 25391, B = 14625298, arrivals 135/173. -/
theorem cell2_arrivals :
    iter 135 14625298 = 1 ∧ iter 173 131627681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14625298 ↔ P 131627681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 14625298 = iter 172 131627681 := by
  decide +kernel
/-- Cell 3 at j = 3173: u = 11 + 3173*16 = 50779, B = 29248786, arrivals 155/79. -/
theorem cell3_arrivals :
    iter 155 29248786 = 1 ∧ iter 79 263239073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29248786 ↔ P 263239073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 29248786 = iter 154 263239073 := by
  decide +kernel
/-- Cell 4 at j = 3173: u = 19 + 3173*32 = 101555, B = 58495762, arrivals 164/132. -/
theorem cell4_arrivals :
    iter 164 58495762 = 1 ∧ iter 132 526461857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58495762 ↔ P 526461857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 58495762 = iter 163 526461857 := by
  decide +kernel
/-- Cell 5 at j = 3173: u = 3 + 3173*64 = 203075, B = 116971282, arrivals 157/119. -/
theorem cell5_arrivals :
    iter 157 116971282 = 1 ∧ iter 119 1052741537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116971282 ↔ P 1052741537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 116971282 = iter 156 1052741537 := by
  decide +kernel
/-- Cell 6 at j = 3173: u = 99 + 3173*128 = 406243, B = 233996050, arrivals 166/188. -/
theorem cell6_arrivals :
    iter 166 233996050 = 1 ∧ iter 188 2105964449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233996050 ↔ P 2105964449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 187, value 2. -/
theorem cell6_meet : iter 187 233996050 = iter 187 2105964449 := by
  decide +kernel
/-- Cell 7 at j = 3173: u = 35 + 3173*256 = 812323, B = 467898130, arrivals 83/102. -/
theorem cell7_arrivals :
    iter 83 467898130 = 1 ∧ iter 102 4211083169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467898130 ↔ P 4211083169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 467898130 ≠ iter k 4211083169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3173: u = 419 + 3173*512 = 1624995, B = 935997202, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 935997202 = 1 ∧ iter 152 8423974817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935997202 ↔ P 8423974817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 2504459. -/
theorem cell8_meet : iter 45 935997202 = iter 45 8423974817 := by
  decide +kernel
/-- Cell 9 at j = 3173: u = 675 + 3173*1024 = 3249827, B = 1871900434, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 1871900434 = 1 ∧ iter 169 16847103905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1871900434 ↔ P 16847103905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 44471234. -/
theorem cell9_meet : iter 26 1871900434 = iter 26 16847103905 := by
  decide +kernel
/-- Cell 10 at j = 3173: u = 163 + 3173*2048 = 6498467, B = 3743117074, arrivals 108/162. -/
theorem cell10_arrivals :
    iter 108 3743117074 = 1 ∧ iter 162 33688053665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3743117074 ↔ P 33688053665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3743117074 = iter 161 33688053665 := by
  decide +kernel
/-- Cell 11 at j = 3173: u = 1187 + 3173*4096 = 12997795, B = 7486730002, arrivals 209/139. -/
theorem cell11_arrivals :
    iter 209 7486730002 = 1 ∧ iter 139 67380570017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7486730002 ↔ P 67380570017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7486730002 = iter 208 67380570017 := by
  decide +kernel
/-- Cell 12 at j = 3173: u = 7331 + 3173*8192 = 26000547, B = 14976315154, arrivals 156/183. -/
theorem cell12_arrivals :
    iter 156 14976315154 = 1 ∧ iter 183 134786836385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14976315154 ↔ P 134786836385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14976315154 ≠ iter k 134786836385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3173: u = 3235 + 3173*16384 = 51989667, B = 29946048274, arrivals 184/173. -/
theorem cell13_arrivals :
    iter 184 29946048274 = 1 ∧ iter 173 269514434465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29946048274 ↔ P 269514434465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29946048274 ≠ iter k 269514434465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3173: u = 11427 + 3173*32768 = 103984291, B = 59894951698, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 59894951698 = 1 ∧ iter 128 539054565281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59894951698 ↔ P 539054565281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 21104399. -/
theorem cell14_meet : iter 40 59894951698 = iter 40 539054565281 := by
  decide +kernel
/-- Cell 16 at j = 3173: u = 27811 + 3173*131072 = 415919267, B = 239569497874, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 239569497874 = 1 ∧ iter 130 2156125480865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239569497874 ↔ P 2156125480865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 445655. -/
theorem cell16_meet : iter 65 239569497874 = iter 65 2156125480865 := by
  decide +kernel
/-- Cell 17 at j = 3173: u = 224419 + 3173*262144 = 832007331, B = 479236222738, arrivals 177/188. -/
theorem cell17_arrivals :
    iter 177 479236222738 = 1 ∧ iter 188 4313126004641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479236222738 ↔ P 4313126004641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 479236222738 ≠ iter k 4313126004641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3173: u = 93347 + 3173*524288 = 1663659171, B = 958267682578, arrivals 178/254. -/
theorem cell18_arrivals :
    iter 178 958267682578 = 1 ∧ iter 254 8624409143201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958267682578 ↔ P 8624409143201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 958267682578 = iter 253 8624409143201 := by
  decide +kernel
/-- Cell 28 at j = 3173: u = 409824419 + 3173*452984832 = 1437730696355, B = 828132881100562, arrivals 221/259. -/
theorem cell28_arrivals :
    iter 221 828132881100562 = 1 ∧ iter 259 7453195929905057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828132881100562 ↔ P 7453195929905057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 828132881100562 = iter 258 7453195929905057 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3173: [1, 7, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7311250 ≠ iter k 65801249 ∧
    iter k 467898130 ≠ iter k 4211083169 ∧
    iter k 14976315154 ≠ iter k 134786836385 ∧
    iter k 29946048274 ≠ iter k 269514434465 ∧
    iter k 479236222738 ≠ iter k 4313126004641 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3173
