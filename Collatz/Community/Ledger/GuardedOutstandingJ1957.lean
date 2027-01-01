set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1957.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1957, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1957 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1957.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1957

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










/-- Cell 0 at j = 1957: u = 0 + 1957*2 = 3914, B = 2254546, arrivals 175/80. -/
theorem cell0_arrivals :
    iter 175 2254546 = 1 ∧ iter 80 20290913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2254546 ↔ P 20290913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2254546 ≠ iter k 20290913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1957: u = 1 + 1957*4 = 7829, B = 4509586, arrivals 100/81. -/
theorem cell1_arrivals :
    iter 100 4509586 = 1 ∧ iter 81 40586273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4509586 ↔ P 40586273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4509586 ≠ iter k 40586273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1957: u = 7 + 1957*8 = 15663, B = 9021970, arrivals 77/112. -/
theorem cell2_arrivals :
    iter 77 9021970 = 1 ∧ iter 112 81197729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9021970 ↔ P 81197729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9021970 ≠ iter k 81197729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1957: u = 11 + 1957*16 = 31323, B = 18042130, arrivals 94/167. -/
theorem cell3_arrivals :
    iter 94 18042130 = 1 ∧ iter 167 162379169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18042130 ↔ P 162379169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18042130 ≠ iter k 162379169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1957: u = 19 + 1957*32 = 62643, B = 36082450, arrivals 176/149. -/
theorem cell4_arrivals :
    iter 176 36082450 = 1 ∧ iter 149 324742049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36082450 ↔ P 324742049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36082450 ≠ iter k 324742049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1957: u = 3 + 1957*64 = 125251, B = 72144658, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 72144658 = 1 ∧ iter 169 649301921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72144658 ↔ P 649301921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 9265835. -/
theorem cell5_meet : iter 41 72144658 = iter 41 649301921 := by
  decide +kernel
/-- Cell 6 at j = 1957: u = 99 + 1957*128 = 250595, B = 144342802, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 144342802 = 1 ∧ iter 170 1299085217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144342802 ↔ P 1299085217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 47. -/
theorem cell6_meet : iter 104 144342802 = iter 104 1299085217 := by
  decide +kernel
/-- Cell 7 at j = 1957: u = 35 + 1957*256 = 501027, B = 288591634, arrivals 68/114. -/
theorem cell7_arrivals :
    iter 68 288591634 = 1 ∧ iter 114 2597324705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288591634 ↔ P 2597324705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 2. -/
theorem cell7_meet : iter 113 288591634 = iter 113 2597324705 := by
  decide +kernel
/-- Cell 8 at j = 1957: u = 419 + 1957*512 = 1002403, B = 577384210, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 577384210 = 1 ∧ iter 115 5196457889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577384210 ↔ P 5196457889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 69, value 5438. -/
theorem cell8_meet : iter 69 577384210 = iter 69 5196457889 := by
  decide +kernel
/-- Cell 9 at j = 1957: u = 675 + 1957*1024 = 2004643, B = 1154674450, arrivals 116/173. -/
theorem cell9_arrivals :
    iter 116 1154674450 = 1 ∧ iter 173 10392070049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154674450 ↔ P 10392070049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1154674450 ≠ iter k 10392070049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1957: u = 163 + 1957*2048 = 4008099, B = 2308665106, arrivals 185/174. -/
theorem cell10_arrivals :
    iter 185 2308665106 = 1 ∧ iter 174 20777985953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2308665106 ↔ P 20777985953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2308665106 ≠ iter k 20777985953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1957: u = 1187 + 1957*4096 = 8017059, B = 4617826066, arrivals 86/86. -/
theorem cell11_arrivals :
    iter 86 4617826066 = 1 ∧ iter 86 41560434593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4617826066 ↔ P 41560434593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 10983080. -/
theorem cell11_meet : iter 42 4617826066 = iter 42 41560434593 := by
  decide +kernel
/-- Cell 12 at j = 1957: u = 7331 + 1957*8192 = 16039075, B = 9238507282, arrivals 157/187. -/
theorem cell12_arrivals :
    iter 157 9238507282 = 1 ∧ iter 187 83146565537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9238507282 ↔ P 83146565537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 9238507282 = iter 186 83146565537 := by
  decide +kernel
/-- Cell 13 at j = 1957: u = 3235 + 1957*16384 = 32066723, B = 18470432530, arrivals 74/139. -/
theorem cell13_arrivals :
    iter 74 18470432530 = 1 ∧ iter 139 166233892769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18470432530 ↔ P 166233892769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18470432530 ≠ iter k 166233892769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1957: u = 11427 + 1957*32768 = 64138403, B = 36943720210, arrivals 197/197. -/
theorem cell14_arrivals :
    iter 197 36943720210 = 1 ∧ iter 197 332493481889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36943720210 ↔ P 332493481889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 5944448. -/
theorem cell14_meet : iter 76 36943720210 = iter 76 332493481889 := by
  decide +kernel
/-- Cell 16 at j = 1957: u = 27811 + 1957*131072 = 256535715, B = 147764571922, arrivals 180/218. -/
theorem cell16_arrivals :
    iter 180 147764571922 = 1 ∧ iter 218 1329881147297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147764571922 ↔ P 1329881147297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 147764571922 = iter 217 1329881147297 := by
  decide +kernel
/-- Cell 17 at j = 1957: u = 224419 + 1957*262144 = 513240227, B = 295626370834, arrivals 219/189. -/
theorem cell17_arrivals :
    iter 219 295626370834 = 1 ∧ iter 189 2660637337505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295626370834 ↔ P 2660637337505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 218, value 2. -/
theorem cell17_meet : iter 218 295626370834 = iter 218 2660637337505 := by
  decide +kernel
/-- Cell 18 at j = 1957: u = 93347 + 1957*524288 = 1026124963, B = 591047978770, arrivals 163/163. -/
theorem cell18_arrivals :
    iter 163 591047978770 = 1 ∧ iter 163 5319431808929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591047978770 ↔ P 5319431808929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 3584. -/
theorem cell18_meet : iter 143 591047978770 = iter 143 5319431808929 := by
  decide +kernel
/-- Cell 28 at j = 1957: u = 409824419 + 1957*452984832 = 886901140643, B = 510855057010450, arrivals 271/214. -/
theorem cell28_arrivals :
    iter 271 510855057010450 = 1 ∧ iter 214 4597695513094049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510855057010450 ↔ P 4597695513094049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 510855057010450 ≠ iter k 4597695513094049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1957: [0, 1, 2, 3, 4, 9, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2254546 ≠ iter k 20290913 ∧
    iter k 4509586 ≠ iter k 40586273 ∧
    iter k 9021970 ≠ iter k 81197729 ∧
    iter k 18042130 ≠ iter k 162379169 ∧
    iter k 36082450 ≠ iter k 324742049 ∧
    iter k 1154674450 ≠ iter k 10392070049 ∧
    iter k 2308665106 ≠ iter k 20777985953 ∧
    iter k 18470432530 ≠ iter k 166233892769 ∧
    iter k 510855057010450 ≠ iter k 4597695513094049 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1957
