set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 198.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 198, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 198 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 198.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ198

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










/-- Cell 0 at j = 198: u = 0 + 198*2 = 396, B = 228178, arrivals 102/110. -/
theorem cell0_arrivals :
    iter 102 228178 = 1 ∧ iter 110 2053601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228178 ↔ P 2053601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 228178 = iter 109 2053601 := by
  decide +kernel
/-- Cell 1 at j = 198: u = 1 + 198*4 = 793, B = 456850, arrivals 95/168. -/
theorem cell1_arrivals :
    iter 95 456850 = 1 ∧ iter 168 4111649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456850 ↔ P 4111649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 456850 ≠ iter k 4111649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 198: u = 7 + 198*8 = 1591, B = 916498, arrivals 42/112. -/
theorem cell2_arrivals :
    iter 42 916498 = 1 ∧ iter 112 8248481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916498 ↔ P 8248481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 916498 = iter 111 8248481 := by
  decide +kernel
/-- Cell 3 at j = 198: u = 11 + 198*16 = 3179, B = 1831186, arrivals 105/75. -/
theorem cell3_arrivals :
    iter 105 1831186 = 1 ∧ iter 75 16480673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1831186 ↔ P 16480673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 1831186 = iter 104 16480673 := by
  decide +kernel
/-- Cell 4 at j = 198: u = 19 + 198*32 = 6355, B = 3660562, arrivals 133/106. -/
theorem cell4_arrivals :
    iter 133 3660562 = 1 ∧ iter 106 32945057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3660562 ↔ P 32945057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3660562 ≠ iter k 32945057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 198: u = 3 + 198*64 = 12675, B = 7300882, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 7300882 = 1 ∧ iter 115 65707937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7300882 ↔ P 65707937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 231266. -/
theorem cell5_meet : iter 24 7300882 = iter 24 65707937 := by
  decide +kernel
/-- Cell 6 at j = 198: u = 99 + 198*128 = 25443, B = 14655250, arrivals 135/173. -/
theorem cell6_arrivals :
    iter 135 14655250 = 1 ∧ iter 173 131897249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14655250 ↔ P 131897249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 14655250 = iter 172 131897249 := by
  decide +kernel
/-- Cell 7 at j = 198: u = 35 + 198*256 = 50723, B = 29216530, arrivals 117/79. -/
theorem cell7_arrivals :
    iter 117 29216530 = 1 ∧ iter 79 262948769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29216530 ↔ P 262948769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 29216530 = iter 116 262948769 := by
  decide +kernel
/-- Cell 8 at j = 198: u = 419 + 198*512 = 101795, B = 58634002, arrivals 148/72. -/
theorem cell8_arrivals :
    iter 148 58634002 = 1 ∧ iter 72 527706017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58634002 ↔ P 527706017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 58634002 = iter 147 527706017 := by
  decide +kernel
/-- Cell 9 at j = 198: u = 675 + 198*1024 = 203427, B = 117174034, arrivals 222/146. -/
theorem cell9_arrivals :
    iter 222 117174034 = 1 ∧ iter 146 1054566305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117174034 ↔ P 1054566305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 117174034 = iter 221 1054566305 := by
  decide +kernel
/-- Cell 10 at j = 198: u = 163 + 198*2048 = 405667, B = 233664274, arrivals 66/185. -/
theorem cell10_arrivals :
    iter 66 233664274 = 1 ∧ iter 185 2102978465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233664274 ↔ P 2102978465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 233664274 ≠ iter k 2102978465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 198: u = 1187 + 198*4096 = 812195, B = 467824402, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 467824402 = 1 ∧ iter 105 4210419617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467824402 ↔ P 4210419617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 111395. -/
theorem cell11_meet : iter 58 467824402 = iter 58 4210419617 := by
  decide +kernel
/-- Cell 12 at j = 198: u = 7331 + 198*8192 = 1629347, B = 938503954, arrivals 122/171. -/
theorem cell12_arrivals :
    iter 122 938503954 = 1 ∧ iter 171 8446535585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938503954 ↔ P 8446535585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 938503954 ≠ iter k 8446535585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 198: u = 3235 + 198*16384 = 3247267, B = 1870425874, arrivals 207/85. -/
theorem cell13_arrivals :
    iter 207 1870425874 = 1 ∧ iter 85 16833832865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1870425874 ↔ P 16833832865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 1870425874 = iter 206 16833832865 := by
  decide +kernel
/-- Cell 14 at j = 198: u = 11427 + 198*32768 = 6499491, B = 3743706898, arrivals 170/108. -/
theorem cell14_arrivals :
    iter 170 3743706898 = 1 ∧ iter 108 33693362081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3743706898 ↔ P 33693362081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 3743706898 = iter 169 33693362081 := by
  decide +kernel
/-- Cell 16 at j = 198: u = 27811 + 198*131072 = 25980067, B = 14964518674, arrivals 156/107. -/
theorem cell16_arrivals :
    iter 156 14964518674 = 1 ∧ iter 107 134680668065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14964518674 ↔ P 134680668065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 14964518674 ≠ iter k 134680668065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 198: u = 224419 + 198*262144 = 52128931, B = 30026264338, arrivals 249/211. -/
theorem cell17_arrivals :
    iter 249 30026264338 = 1 ∧ iter 211 270236379041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30026264338 ↔ P 270236379041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 248, value 2. -/
theorem cell17_meet : iter 248 30026264338 = iter 248 270236379041 := by
  decide +kernel
/-- Cell 18 at j = 198: u = 93347 + 198*524288 = 103902371, B = 59847765778, arrivals 158/174. -/
theorem cell18_arrivals :
    iter 158 59847765778 = 1 ∧ iter 174 538629892001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59847765778 ↔ P 538629892001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 59847765778 = iter 173 538629892001 := by
  decide +kernel
/-- Cell 28 at j = 198: u = 409824419 + 198*452984832 = 90100821155, B = 51898072985362, arrivals 217/182. -/
theorem cell28_arrivals :
    iter 217 51898072985362 = 1 ∧ iter 182 467082656868257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51898072985362 ↔ P 467082656868257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 51898072985362 ≠ iter k 467082656868257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 198: [1, 4, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 456850 ≠ iter k 4111649 ∧
    iter k 3660562 ≠ iter k 32945057 ∧
    iter k 233664274 ≠ iter k 2102978465 ∧
    iter k 938503954 ≠ iter k 8446535585 ∧
    iter k 14964518674 ≠ iter k 134680668065 ∧
    iter k 51898072985362 ≠ iter k 467082656868257 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ198
