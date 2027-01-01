set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4002.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4002, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4002 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4002.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4002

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










/-- Cell 0 at j = 4002: u = 0 + 4002*2 = 8004, B = 4610386, arrivals 108/165. -/
theorem cell0_arrivals :
    iter 108 4610386 = 1 ∧ iter 165 41493473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4610386 ↔ P 41493473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4610386 ≠ iter k 41493473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4002: u = 1 + 4002*4 = 16009, B = 9221266, arrivals 128/101. -/
theorem cell1_arrivals :
    iter 128 9221266 = 1 ∧ iter 101 82991393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9221266 ↔ P 82991393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9221266 ≠ iter k 82991393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4002: u = 7 + 4002*8 = 32023, B = 18445330, arrivals 129/148. -/
theorem cell2_arrivals :
    iter 129 18445330 = 1 ∧ iter 148 166007969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18445330 ↔ P 166007969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18445330 ≠ iter k 166007969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4002: u = 11 + 4002*16 = 64043, B = 36888850, arrivals 122/168. -/
theorem cell3_arrivals :
    iter 122 36888850 = 1 ∧ iter 168 331999649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36888850 ↔ P 331999649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 36888850 = iter 167 331999649 := by
  decide +kernel
/-- Cell 4 at j = 4002: u = 19 + 4002*32 = 128083, B = 73775890, arrivals 131/215. -/
theorem cell4_arrivals :
    iter 131 73775890 = 1 ∧ iter 215 663983009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73775890 ↔ P 663983009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 214, value 2. -/
theorem cell4_meet : iter 214 73775890 = iter 214 663983009 := by
  decide +kernel
/-- Cell 5 at j = 4002: u = 3 + 4002*64 = 256131, B = 147531538, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 147531538 = 1 ∧ iter 143 1327783841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147531538 ↔ P 1327783841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 42059351. -/
theorem cell5_meet : iter 24 147531538 = iter 24 1327783841 := by
  decide +kernel
/-- Cell 6 at j = 4002: u = 99 + 4002*128 = 512355, B = 295116562, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 295116562 = 1 ∧ iter 125 2656049057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295116562 ↔ P 2656049057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 5615264. -/
theorem cell6_meet : iter 39 295116562 = iter 39 2656049057 := by
  decide +kernel
/-- Cell 7 at j = 4002: u = 35 + 4002*256 = 1024547, B = 590139154, arrivals 161/172. -/
theorem cell7_arrivals :
    iter 161 590139154 = 1 ∧ iter 172 5311252385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590139154 ↔ P 5311252385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 590139154 ≠ iter k 5311252385 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4002: u = 419 + 4002*512 = 2049443, B = 1180479250, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1180479250 = 1 ∧ iter 135 10624313249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180479250 ↔ P 10624313249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 103988. -/
theorem cell8_meet : iter 42 1180479250 = iter 42 10624313249 := by
  decide +kernel
/-- Cell 9 at j = 4002: u = 675 + 4002*1024 = 4098723, B = 2360864530, arrivals 174/147. -/
theorem cell9_arrivals :
    iter 174 2360864530 = 1 ∧ iter 147 21247780769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2360864530 ↔ P 21247780769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2360864530 ≠ iter k 21247780769 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4002: u = 163 + 4002*2048 = 8196259, B = 4721045266, arrivals 137/183. -/
theorem cell10_arrivals :
    iter 137 4721045266 = 1 ∧ iter 183 42489407393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4721045266 ↔ P 42489407393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4721045266 = iter 182 42489407393 := by
  decide +kernel
/-- Cell 11 at j = 4002: u = 1187 + 4002*4096 = 16393379, B = 9442586386, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9442586386 = 1 ∧ iter 176 84983277473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9442586386 ↔ P 84983277473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 35489711. -/
theorem cell11_meet : iter 35 9442586386 = iter 35 84983277473 := by
  decide +kernel
/-- Cell 12 at j = 4002: u = 7331 + 4002*8192 = 32791715, B = 18888027922, arrivals 204/223. -/
theorem cell12_arrivals :
    iter 204 18888027922 = 1 ∧ iter 223 169992251297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18888027922 ↔ P 169992251297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18888027922 ≠ iter k 169992251297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4002: u = 3235 + 4002*16384 = 65572003, B = 37769473810, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 37769473810 = 1 ∧ iter 151 339925264289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37769473810 ↔ P 339925264289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 3201221. -/
theorem cell13_meet : iter 69 37769473810 = iter 69 339925264289 := by
  decide +kernel
/-- Cell 14 at j = 4002: u = 11427 + 4002*32768 = 131148963, B = 75541802770, arrivals 179/198. -/
theorem cell14_arrivals :
    iter 179 75541802770 = 1 ∧ iter 198 679876224929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75541802770 ↔ P 679876224929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75541802770 ≠ iter k 679876224929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4002: u = 27811 + 4002*131072 = 524577955, B = 302156902162, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 302156902162 = 1 ∧ iter 173 2719412119457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302156902162 ↔ P 2719412119457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 2271297368. -/
theorem cell16_meet : iter 34 302156902162 = iter 34 2719412119457 := by
  decide +kernel
/-- Cell 17 at j = 4002: u = 224419 + 4002*262144 = 1049324707, B = 604411031314, arrivals 228/247. -/
theorem cell17_arrivals :
    iter 228 604411031314 = 1 ∧ iter 247 5439699281825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604411031314 ↔ P 5439699281825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 604411031314 ≠ iter k 5439699281825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4002: u = 93347 + 4002*524288 = 2098293923, B = 1208617299730, arrivals 140/210. -/
theorem cell18_arrivals :
    iter 140 1208617299730 = 1 ∧ iter 210 10877555697569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208617299730 ↔ P 10877555697569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1208617299730 = iter 209 10877555697569 := by
  decide +kernel
/-- Cell 28 at j = 4002: u = 409824419 + 4002*452984832 = 1813255122083, B = 1044434950319890, arrivals 421/245. -/
theorem cell28_arrivals :
    iter 421 1044434950319890 = 1 ∧ iter 245 9399914552879009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044434950319890 ↔ P 9399914552879009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 420, value 2. -/
theorem cell28_meet : iter 420 1044434950319890 = iter 420 9399914552879009 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4002: [0, 1, 2, 7, 9, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4610386 ≠ iter k 41493473 ∧
    iter k 9221266 ≠ iter k 82991393 ∧
    iter k 18445330 ≠ iter k 166007969 ∧
    iter k 590139154 ≠ iter k 5311252385 ∧
    iter k 2360864530 ≠ iter k 21247780769 ∧
    iter k 18888027922 ≠ iter k 169992251297 ∧
    iter k 75541802770 ≠ iter k 679876224929 ∧
    iter k 604411031314 ≠ iter k 5439699281825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4002
