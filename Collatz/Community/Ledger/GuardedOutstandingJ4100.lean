set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4100.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4100, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4100 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4100.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4100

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










/-- Cell 0 at j = 4100: u = 0 + 4100*2 = 8200, B = 4723282, arrivals 70/173. -/
theorem cell0_arrivals :
    iter 70 4723282 = 1 ∧ iter 173 42509537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4723282 ↔ P 42509537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4723282 ≠ iter k 42509537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4100: u = 1 + 4100*4 = 16401, B = 9447058, arrivals 174/147. -/
theorem cell1_arrivals :
    iter 174 9447058 = 1 ∧ iter 147 85023521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9447058 ↔ P 85023521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9447058 ≠ iter k 85023521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4100: u = 7 + 4100*8 = 32807, B = 18896914, arrivals 129/129. -/
theorem cell2_arrivals :
    iter 129 18896914 = 1 ∧ iter 129 170072225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18896914 ↔ P 170072225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 101126. -/
theorem cell2_meet : iter 44 18896914 = iter 44 170072225 := by
  decide +kernel
/-- Cell 3 at j = 4100: u = 11 + 4100*16 = 65611, B = 37792018, arrivals 176/157. -/
theorem cell3_arrivals :
    iter 176 37792018 = 1 ∧ iter 157 340128161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37792018 ↔ P 340128161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37792018 ≠ iter k 340128161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4100: u = 19 + 4100*32 = 131219, B = 75582226, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 75582226 = 1 ∧ iter 177 680240033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75582226 ↔ P 680240033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 2128151. -/
theorem cell4_meet : iter 21 75582226 = iter 21 680240033 := by
  decide +kernel
/-- Cell 5 at j = 4100: u = 3 + 4100*64 = 262403, B = 151144210, arrivals 113/94. -/
theorem cell5_arrivals :
    iter 113 151144210 = 1 ∧ iter 94 1360297889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151144210 ↔ P 1360297889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 151144210 ≠ iter k 1360297889 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4100: u = 99 + 4100*128 = 524899, B = 302341906, arrivals 76/125. -/
theorem cell6_arrivals :
    iter 76 302341906 = 1 ∧ iter 125 2721077153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302341906 ↔ P 2721077153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 302341906 ≠ iter k 2721077153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4100: u = 35 + 4100*256 = 1049635, B = 604589842, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 604589842 = 1 ∧ iter 123 5441308577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604589842 ↔ P 5441308577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60527252. -/
theorem cell7_meet : iter 16 604589842 = iter 16 5441308577 := by
  decide +kernel
/-- Cell 8 at j = 4100: u = 419 + 4100*512 = 2099619, B = 1209380626, arrivals 181/200. -/
theorem cell8_arrivals :
    iter 181 1209380626 = 1 ∧ iter 200 10884425633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209380626 ↔ P 10884425633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1209380626 ≠ iter k 10884425633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4100: u = 675 + 4100*1024 = 4199075, B = 2418667282, arrivals 125/177. -/
theorem cell9_arrivals :
    iter 125 2418667282 = 1 ∧ iter 177 21768005537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2418667282 ↔ P 21768005537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2418667282 = iter 176 21768005537 := by
  decide +kernel
/-- Cell 10 at j = 4100: u = 163 + 4100*2048 = 8396963, B = 4836650770, arrivals 110/183. -/
theorem cell10_arrivals :
    iter 110 4836650770 = 1 ∧ iter 183 43529856929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4836650770 ↔ P 43529856929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4836650770 ≠ iter k 43529856929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4100: u = 1187 + 4100*4096 = 16794787, B = 9673797394, arrivals 130/100. -/
theorem cell11_arrivals :
    iter 130 9673797394 = 1 ∧ iter 100 87064176545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9673797394 ↔ P 87064176545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 9673797394 = iter 129 87064176545 := by
  decide +kernel
/-- Cell 12 at j = 4100: u = 7331 + 4100*8192 = 33594531, B = 19350449938, arrivals 139/242. -/
theorem cell12_arrivals :
    iter 139 19350449938 = 1 ∧ iter 242 174154049441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19350449938 ↔ P 174154049441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19350449938 ≠ iter k 174154049441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4100: u = 3235 + 4100*16384 = 67177635, B = 38694317842, arrivals 205/213. -/
theorem cell13_arrivals :
    iter 205 38694317842 = 1 ∧ iter 213 348248860577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38694317842 ↔ P 348248860577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 38694317842 = iter 212 348248860577 := by
  decide +kernel
/-- Cell 14 at j = 4100: u = 11427 + 4100*32768 = 134360227, B = 77391490834, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 77391490834 = 1 ∧ iter 130 696523417505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77391490834 ↔ P 696523417505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 25884650. -/
theorem cell14_meet : iter 48 77391490834 = iter 48 696523417505 := by
  decide +kernel
/-- Cell 16 at j = 4100: u = 27811 + 4100*131072 = 537423011, B = 309555654418, arrivals 208/189. -/
theorem cell16_arrivals :
    iter 208 309555654418 = 1 ∧ iter 189 2786000889761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309555654418 ↔ P 2786000889761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 309555654418 ≠ iter k 2786000889761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4100: u = 224419 + 4100*262144 = 1075014819, B = 619208535826, arrivals 228/209. -/
theorem cell17_arrivals :
    iter 228 619208535826 = 1 ∧ iter 209 5572876822433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619208535826 ↔ P 5572876822433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 619208535826 ≠ iter k 5572876822433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4100: u = 93347 + 4100*524288 = 2149674147, B = 1238212308754, arrivals 210/237. -/
theorem cell18_arrivals :
    iter 210 1238212308754 = 1 ∧ iter 237 11143910778785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238212308754 ↔ P 11143910778785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1238212308754 ≠ iter k 11143910778785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4100: u = 409824419 + 4100*452984832 = 1857647635619, B = 1070005038116626, arrivals 253/264. -/
theorem cell28_arrivals :
    iter 253 1070005038116626 = 1 ∧ iter 264 9630045343049633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070005038116626 ↔ P 9630045343049633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1070005038116626 ≠ iter k 9630045343049633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 4100: [0, 1, 3, 5, 6, 8, 10, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4723282 ≠ iter k 42509537 ∧
    iter k 9447058 ≠ iter k 85023521 ∧
    iter k 37792018 ≠ iter k 340128161 ∧
    iter k 151144210 ≠ iter k 1360297889 ∧
    iter k 302341906 ≠ iter k 2721077153 ∧
    iter k 1209380626 ≠ iter k 10884425633 ∧
    iter k 4836650770 ≠ iter k 43529856929 ∧
    iter k 19350449938 ≠ iter k 174154049441 ∧
    iter k 309555654418 ≠ iter k 2786000889761 ∧
    iter k 619208535826 ≠ iter k 5572876822433 ∧
    iter k 1238212308754 ≠ iter k 11143910778785 ∧
    iter k 1070005038116626 ≠ iter k 9630045343049633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4100
