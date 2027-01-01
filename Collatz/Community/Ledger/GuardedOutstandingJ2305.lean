set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2305.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2305, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2305 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2305.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2305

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










/-- Cell 0 at j = 2305: u = 0 + 2305*2 = 4610, B = 2655442, arrivals 85/188. -/
theorem cell0_arrivals :
    iter 85 2655442 = 1 ∧ iter 188 23898977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2655442 ↔ P 23898977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2655442 ≠ iter k 23898977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2305: u = 1 + 2305*4 = 9221, B = 5311378, arrivals 67/86. -/
theorem cell1_arrivals :
    iter 67 5311378 = 1 ∧ iter 86 47802401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5311378 ↔ P 47802401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5311378 ≠ iter k 47802401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2305: u = 7 + 2305*8 = 18447, B = 10625554, arrivals 98/117. -/
theorem cell2_arrivals :
    iter 98 10625554 = 1 ∧ iter 117 95629985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10625554 ↔ P 95629985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10625554 ≠ iter k 95629985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2305: u = 11 + 2305*16 = 36891, B = 21249298, arrivals 107/88. -/
theorem cell3_arrivals :
    iter 107 21249298 = 1 ∧ iter 88 191243681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21249298 ↔ P 191243681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21249298 ≠ iter k 191243681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2305: u = 19 + 2305*32 = 73779, B = 42496786, arrivals 192/89. -/
theorem cell4_arrivals :
    iter 192 42496786 = 1 ∧ iter 89 382471073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42496786 ↔ P 382471073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42496786 ≠ iter k 382471073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2305: u = 3 + 2305*64 = 147523, B = 84973330, arrivals 128/120. -/
theorem cell5_arrivals :
    iter 128 84973330 = 1 ∧ iter 120 764759969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84973330 ↔ P 764759969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 84973330 = iter 127 764759969 := by
  decide +kernel
/-- Cell 6 at j = 2305: u = 99 + 2305*128 = 295139, B = 170000146, arrivals 175/240. -/
theorem cell6_arrivals :
    iter 175 170000146 = 1 ∧ iter 240 1530001313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170000146 ↔ P 1530001313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 170000146 ≠ iter k 1530001313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2305: u = 35 + 2305*256 = 590115, B = 339906322, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 339906322 = 1 ∧ iter 149 3059156897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339906322 ↔ P 3059156897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 51043520. -/
theorem cell7_meet : iter 17 339906322 = iter 17 3059156897 := by
  decide +kernel
/-- Cell 8 at j = 2305: u = 419 + 2305*512 = 1180579, B = 680013586, arrivals 234/234. -/
theorem cell8_arrivals :
    iter 234 680013586 = 1 ∧ iter 234 6120122273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680013586 ↔ P 6120122273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 193863152. -/
theorem cell8_meet : iter 24 680013586 = iter 24 6120122273 := by
  decide +kernel
/-- Cell 9 at j = 2305: u = 675 + 2305*1024 = 2360995, B = 1359933202, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1359933202 = 1 ∧ iter 124 12239398817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1359933202 ↔ P 12239398817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 129233171. -/
theorem cell9_meet : iter 24 1359933202 = iter 24 12239398817 := by
  decide +kernel
/-- Cell 10 at j = 2305: u = 163 + 2305*2048 = 4720803, B = 2719182610, arrivals 95/179. -/
theorem cell10_arrivals :
    iter 95 2719182610 = 1 ∧ iter 179 24472643489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2719182610 ↔ P 24472643489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2719182610 = iter 178 24472643489 := by
  decide +kernel
/-- Cell 11 at j = 2305: u = 1187 + 2305*4096 = 9442467, B = 5438861074, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5438861074 = 1 ∧ iter 199 48949749665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5438861074 ↔ P 48949749665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 90, value 116822. -/
theorem cell11_meet : iter 90 5438861074 = iter 90 48949749665 := by
  decide +kernel
/-- Cell 12 at j = 2305: u = 7331 + 2305*8192 = 18889891, B = 10880577298, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 10880577298 = 1 ∧ iter 127 97925195681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10880577298 ↔ P 97925195681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 87, value 207731. -/
theorem cell12_meet : iter 87 10880577298 = iter 87 97925195681 := by
  decide +kernel
/-- Cell 13 at j = 2305: u = 3235 + 2305*16384 = 37768355, B = 21754572562, arrivals 163/201. -/
theorem cell13_arrivals :
    iter 163 21754572562 = 1 ∧ iter 201 195791153057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21754572562 ↔ P 195791153057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21754572562 = iter 200 195791153057 := by
  decide +kernel
/-- Cell 14 at j = 2305: u = 11427 + 2305*32768 = 75541667, B = 43512000274, arrivals 126/178. -/
theorem cell14_arrivals :
    iter 126 43512000274 = 1 ∧ iter 178 391608002465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43512000274 ↔ P 391608002465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 43512000274 = iter 177 391608002465 := by
  decide +kernel
/-- Cell 16 at j = 2305: u = 27811 + 2305*131072 = 302148771, B = 174037692178, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 174037692178 = 1 ∧ iter 185 1566339229601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174037692178 ↔ P 1566339229601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 4092842. -/
theorem cell16_meet : iter 55 174037692178 = iter 55 1566339229601 := by
  decide +kernel
/-- Cell 17 at j = 2305: u = 224419 + 2305*262144 = 604466339, B = 348172611346, arrivals 132/167. -/
theorem cell17_arrivals :
    iter 132 348172611346 = 1 ∧ iter 167 3133553502113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348172611346 ↔ P 3133553502113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 348172611346 ≠ iter k 3133553502113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2305: u = 93347 + 2305*524288 = 1208577187, B = 696140459794, arrivals 187/282. -/
theorem cell18_arrivals :
    iter 187 696140459794 = 1 ∧ iter 282 6265264138145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696140459794 ↔ P 6265264138145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 696140459794 ≠ iter k 6265264138145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2305: u = 409824419 + 2305*452984832 = 1044539862179, B = 601654960615186, arrivals 173/287. -/
theorem cell28_arrivals :
    iter 173 601654960615186 = 1 ∧ iter 287 5414894645536673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601654960615186 ↔ P 5414894645536673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 601654960615186 = iter 286 5414894645536673 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2305: [0, 1, 2, 3, 4, 6, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2655442 ≠ iter k 23898977 ∧
    iter k 5311378 ≠ iter k 47802401 ∧
    iter k 10625554 ≠ iter k 95629985 ∧
    iter k 21249298 ≠ iter k 191243681 ∧
    iter k 42496786 ≠ iter k 382471073 ∧
    iter k 170000146 ≠ iter k 1530001313 ∧
    iter k 348172611346 ≠ iter k 3133553502113 ∧
    iter k 696140459794 ≠ iter k 6265264138145 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2305
