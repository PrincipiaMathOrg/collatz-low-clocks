set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3180.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3180, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3180 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3180.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3180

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










/-- Cell 0 at j = 3180: u = 0 + 3180*2 = 6360, B = 3663442, arrivals 98/171. -/
theorem cell0_arrivals :
    iter 98 3663442 = 1 ∧ iter 171 32970977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3663442 ↔ P 32970977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3663442 ≠ iter k 32970977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3180: u = 1 + 3180*4 = 12721, B = 7327378, arrivals 45/264. -/
theorem cell1_arrivals :
    iter 45 7327378 = 1 ∧ iter 264 65946401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7327378 ↔ P 65946401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7327378 ≠ iter k 65946401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3180: u = 7 + 3180*8 = 25447, B = 14657554, arrivals 70/116. -/
theorem cell2_arrivals :
    iter 70 14657554 = 1 ∧ iter 116 131917985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14657554 ↔ P 131917985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14657554 = iter 115 131917985 := by
  decide +kernel
/-- Cell 3 at j = 3180: u = 11 + 3180*16 = 50891, B = 29313298, arrivals 147/201. -/
theorem cell3_arrivals :
    iter 147 29313298 = 1 ∧ iter 201 263819681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29313298 ↔ P 263819681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 200, value 2. -/
theorem cell3_meet : iter 200 29313298 = iter 200 263819681 := by
  decide +kernel
/-- Cell 4 at j = 3180: u = 19 + 3180*32 = 101779, B = 58624786, arrivals 118/145. -/
theorem cell4_arrivals :
    iter 118 58624786 = 1 ∧ iter 145 527623073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58624786 ↔ P 527623073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58624786 ≠ iter k 527623073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3180: u = 3 + 3180*64 = 203523, B = 117229330, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 117229330 = 1 ∧ iter 119 1055063969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117229330 ↔ P 1055063969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 38. -/
theorem cell5_meet : iter 104 117229330 = iter 104 1055063969 := by
  decide +kernel
/-- Cell 6 at j = 3180: u = 99 + 3180*128 = 407139, B = 234512146, arrivals 150/104. -/
theorem cell6_arrivals :
    iter 150 234512146 = 1 ∧ iter 104 2110609313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234512146 ↔ P 2110609313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 234512146 = iter 149 2110609313 := by
  decide +kernel
/-- Cell 7 at j = 3180: u = 35 + 3180*256 = 814115, B = 468930322, arrivals 224/224. -/
theorem cell7_arrivals :
    iter 224 468930322 = 1 ∧ iter 224 4220372897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468930322 ↔ P 4220372897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46945982. -/
theorem cell7_meet : iter 16 468930322 = iter 16 4220372897 := by
  decide +kernel
/-- Cell 8 at j = 3180: u = 419 + 3180*512 = 1628579, B = 938061586, arrivals 141/133. -/
theorem cell8_arrivals :
    iter 141 938061586 = 1 ∧ iter 133 8442554273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938061586 ↔ P 8442554273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 938061586 = iter 140 8442554273 := by
  decide +kernel
/-- Cell 9 at j = 3180: u = 675 + 3180*1024 = 3256995, B = 1876029202, arrivals 226/123. -/
theorem cell9_arrivals :
    iter 226 1876029202 = 1 ∧ iter 123 16884262817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1876029202 ↔ P 16884262817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1876029202 ≠ iter k 16884262817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3180: u = 163 + 3180*2048 = 6512803, B = 3751374610, arrivals 86/319. -/
theorem cell10_arrivals :
    iter 86 3751374610 = 1 ∧ iter 319 33762371489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3751374610 ↔ P 33762371489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3751374610 ≠ iter k 33762371489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3180: u = 1187 + 3180*4096 = 13026467, B = 7503245074, arrivals 155/125. -/
theorem cell11_arrivals :
    iter 155 7503245074 = 1 ∧ iter 125 67529205665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7503245074 ↔ P 67529205665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 7503245074 = iter 154 67529205665 := by
  decide +kernel
/-- Cell 12 at j = 3180: u = 7331 + 3180*8192 = 26057891, B = 15009345298, arrivals 126/191. -/
theorem cell12_arrivals :
    iter 126 15009345298 = 1 ∧ iter 191 135084107681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15009345298 ↔ P 135084107681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15009345298 ≠ iter k 135084107681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3180: u = 3235 + 3180*16384 = 52104355, B = 30012108562, arrivals 173/211. -/
theorem cell13_arrivals :
    iter 173 30012108562 = 1 ∧ iter 211 270108977057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30012108562 ↔ P 270108977057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 30012108562 = iter 210 270108977057 := by
  decide +kernel
/-- Cell 14 at j = 3180: u = 11427 + 3180*32768 = 104213667, B = 60027072274, arrivals 185/128. -/
theorem cell14_arrivals :
    iter 185 60027072274 = 1 ∧ iter 128 540243650465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60027072274 ↔ P 540243650465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60027072274 ≠ iter k 540243650465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3180: u = 27811 + 3180*131072 = 416836771, B = 240097980178, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 240097980178 = 1 ∧ iter 214 2160881821601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240097980178 ↔ P 2160881821601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 38113067. -/
theorem cell16_meet : iter 57 240097980178 = iter 57 2160881821601 := by
  decide +kernel
/-- Cell 17 at j = 3180: u = 224419 + 3180*262144 = 833842339, B = 480293187346, arrivals 234/131. -/
theorem cell17_arrivals :
    iter 234 480293187346 = 1 ∧ iter 131 4322638686113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480293187346 ↔ P 4322638686113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 480293187346 ≠ iter k 4322638686113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3180: u = 93347 + 3180*524288 = 1667329187, B = 960381611794, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 960381611794 = 1 ∧ iter 170 8643434506145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960381611794 ↔ P 8643434506145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 1207271. -/
theorem cell18_meet : iter 83 960381611794 = iter 83 8643434506145 := by
  decide +kernel
/-- Cell 28 at j = 3180: u = 409824419 + 3180*452984832 = 1440901590179, B = 829959315943186, arrivals 194/297. -/
theorem cell28_arrivals :
    iter 194 829959315943186 = 1 ∧ iter 297 7469633843488673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829959315943186 ↔ P 7469633843488673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 829959315943186 ≠ iter k 7469633843488673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3180: [0, 1, 4, 9, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3663442 ≠ iter k 32970977 ∧
    iter k 7327378 ≠ iter k 65946401 ∧
    iter k 58624786 ≠ iter k 527623073 ∧
    iter k 1876029202 ≠ iter k 16884262817 ∧
    iter k 3751374610 ≠ iter k 33762371489 ∧
    iter k 15009345298 ≠ iter k 135084107681 ∧
    iter k 60027072274 ≠ iter k 540243650465 ∧
    iter k 480293187346 ≠ iter k 4322638686113 ∧
    iter k 829959315943186 ≠ iter k 7469633843488673 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3180
