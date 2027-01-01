set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2605.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2605, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2605 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2605.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2605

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










/-- Cell 0 at j = 2605: u = 0 + 2605*2 = 5210, B = 3001042, arrivals 93/204. -/
theorem cell0_arrivals :
    iter 93 3001042 = 1 ∧ iter 204 27009377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3001042 ↔ P 27009377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3001042 ≠ iter k 27009377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2605: u = 1 + 2605*4 = 10421, B = 6002578, arrivals 102/132. -/
theorem cell1_arrivals :
    iter 102 6002578 = 1 ∧ iter 132 54023201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6002578 ↔ P 54023201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 6002578 = iter 131 54023201 := by
  decide +kernel
/-- Cell 2 at j = 2605: u = 7 + 2605*8 = 20847, B = 12007954, arrivals 111/103. -/
theorem cell2_arrivals :
    iter 111 12007954 = 1 ∧ iter 103 108071585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12007954 ↔ P 108071585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 12007954 = iter 110 108071585 := by
  decide +kernel
/-- Cell 3 at j = 2605: u = 11 + 2605*16 = 41691, B = 24014098, arrivals 196/196. -/
theorem cell3_arrivals :
    iter 196 24014098 = 1 ∧ iter 196 216126881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24014098 ↔ P 216126881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 23186. -/
theorem cell3_meet : iter 75 24014098 = iter 75 216126881 := by
  decide +kernel
/-- Cell 4 at j = 2605: u = 19 + 2605*32 = 83379, B = 48026386, arrivals 97/235. -/
theorem cell4_arrivals :
    iter 97 48026386 = 1 ∧ iter 235 432237473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48026386 ↔ P 432237473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 234, value 2. -/
theorem cell4_meet : iter 234 48026386 = iter 234 432237473 := by
  decide +kernel
/-- Cell 5 at j = 2605: u = 3 + 2605*64 = 166723, B = 96032530, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 96032530 = 1 ∧ iter 144 864292769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96032530 ↔ P 864292769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 2576. -/
theorem cell5_meet : iter 77 96032530 = iter 77 864292769 := by
  decide +kernel
/-- Cell 6 at j = 2605: u = 99 + 2605*128 = 333539, B = 192118546, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 192118546 = 1 ∧ iter 115 1729066913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192118546 ↔ P 1729066913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 15404213. -/
theorem cell6_meet : iter 29 192118546 = iter 29 1729066913 := by
  decide +kernel
/-- Cell 7 at j = 2605: u = 35 + 2605*256 = 666915, B = 384143122, arrivals 211/127. -/
theorem cell7_arrivals :
    iter 211 384143122 = 1 ∧ iter 127 3457288097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384143122 ↔ P 3457288097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 210, value 2. -/
theorem cell7_meet : iter 210 384143122 = iter 210 3457288097 := by
  decide +kernel
/-- Cell 8 at j = 2605: u = 419 + 2605*512 = 1334179, B = 768487186, arrivals 174/201. -/
theorem cell8_arrivals :
    iter 174 768487186 = 1 ∧ iter 201 6916384673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768487186 ↔ P 6916384673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 768487186 ≠ iter k 6916384673 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2605: u = 675 + 2605*1024 = 2668195, B = 1536880402, arrivals 75/140. -/
theorem cell9_arrivals :
    iter 75 1536880402 = 1 ∧ iter 140 13831923617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1536880402 ↔ P 13831923617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1536880402 ≠ iter k 13831923617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2605: u = 163 + 2605*2048 = 5335203, B = 3073077010, arrivals 214/214. -/
theorem cell10_arrivals :
    iter 214 3073077010 = 1 ∧ iter 214 27657693089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3073077010 ↔ P 27657693089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 398. -/
theorem cell10_meet : iter 137 3073077010 = iter 137 27657693089 := by
  decide +kernel
/-- Cell 11 at j = 2605: u = 1187 + 2605*4096 = 10671267, B = 6146649874, arrivals 139/280. -/
theorem cell11_arrivals :
    iter 139 6146649874 = 1 ∧ iter 280 55319848865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6146649874 ↔ P 55319848865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6146649874 ≠ iter k 55319848865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2605: u = 7331 + 2605*8192 = 21347491, B = 12296154898, arrivals 159/124. -/
theorem cell12_arrivals :
    iter 159 12296154898 = 1 ∧ iter 124 110665394081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12296154898 ↔ P 110665394081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12296154898 ≠ iter k 110665394081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2605: u = 3235 + 2605*16384 = 42683555, B = 24585727762, arrivals 217/263. -/
theorem cell13_arrivals :
    iter 217 24585727762 = 1 ∧ iter 263 221271549857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24585727762 ↔ P 221271549857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 262, value 2. -/
theorem cell13_meet : iter 262 24585727762 = iter 262 221271549857 := by
  decide +kernel
/-- Cell 14 at j = 2605: u = 11427 + 2605*32768 = 85372067, B = 49174310674, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 49174310674 = 1 ∧ iter 145 442568796065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49174310674 ↔ P 442568796065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 128, value 497. -/
theorem cell14_meet : iter 128 49174310674 = iter 128 442568796065 := by
  decide +kernel
/-- Cell 16 at j = 2605: u = 27811 + 2605*131072 = 341470371, B = 196686933778, arrivals 163/128. -/
theorem cell16_arrivals :
    iter 163 196686933778 = 1 ∧ iter 128 1770182404001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196686933778 ↔ P 1770182404001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196686933778 ≠ iter k 1770182404001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2605: u = 224419 + 2605*262144 = 683109539, B = 393471094546, arrivals 126/183. -/
theorem cell17_arrivals :
    iter 126 393471094546 = 1 ∧ iter 183 3541239850913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393471094546 ↔ P 3541239850913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 393471094546 ≠ iter k 3541239850913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2605: u = 93347 + 2605*524288 = 1365863587, B = 786737426194, arrivals 195/146. -/
theorem cell18_arrivals :
    iter 195 786737426194 = 1 ∧ iter 146 7080636835745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786737426194 ↔ P 7080636835745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 786737426194 ≠ iter k 7080636835745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2605: u = 409824419 + 2605*452984832 = 1180435311779, B = 679930739584786, arrivals 135/284. -/
theorem cell28_arrivals :
    iter 135 679930739584786 = 1 ∧ iter 284 6119376656263073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679930739584786 ↔ P 6119376656263073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 679930739584786 ≠ iter k 6119376656263073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2605: [0, 8, 9, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3001042 ≠ iter k 27009377 ∧
    iter k 768487186 ≠ iter k 6916384673 ∧
    iter k 1536880402 ≠ iter k 13831923617 ∧
    iter k 6146649874 ≠ iter k 55319848865 ∧
    iter k 12296154898 ≠ iter k 110665394081 ∧
    iter k 196686933778 ≠ iter k 1770182404001 ∧
    iter k 393471094546 ≠ iter k 3541239850913 ∧
    iter k 786737426194 ≠ iter k 7080636835745 ∧
    iter k 679930739584786 ≠ iter k 6119376656263073 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2605
