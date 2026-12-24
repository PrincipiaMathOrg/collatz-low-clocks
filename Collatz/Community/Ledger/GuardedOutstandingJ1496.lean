set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1496.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1496, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1496 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1496.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1496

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










/-- Cell 0 at j = 1496: u = 0 + 1496*2 = 2992, B = 1723474, arrivals 116/116. -/
theorem cell0_arrivals :
    iter 116 1723474 = 1 ∧ iter 116 15511265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1723474 ↔ P 15511265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 1460. -/
theorem cell0_meet : iter 53 1723474 = iter 53 15511265 := by
  decide +kernel
/-- Cell 1 at j = 1496: u = 1 + 1496*4 = 5985, B = 3447442, arrivals 106/106. -/
theorem cell1_arrivals :
    iter 106 3447442 = 1 ∧ iter 106 31026977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3447442 ↔ P 31026977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 145604. -/
theorem cell1_meet : iter 22 3447442 = iter 22 31026977 := by
  decide +kernel
/-- Cell 2 at j = 1496: u = 7 + 1496*8 = 11975, B = 6897682, arrivals 107/183. -/
theorem cell2_arrivals :
    iter 107 6897682 = 1 ∧ iter 183 62079137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6897682 ↔ P 62079137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6897682 = iter 182 62079137 := by
  decide +kernel
/-- Cell 3 at j = 1496: u = 11 + 1496*16 = 23947, B = 13793554, arrivals 108/108. -/
theorem cell3_arrivals :
    iter 108 13793554 = 1 ∧ iter 108 124141985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13793554 ↔ P 124141985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 1891802. -/
theorem cell3_meet : iter 52 13793554 = iter 52 124141985 := by
  decide +kernel
/-- Cell 4 at j = 1496: u = 19 + 1496*32 = 47891, B = 27585298, arrivals 212/212. -/
theorem cell4_arrivals :
    iter 212 27585298 = 1 ∧ iter 212 248267681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27585298 ↔ P 248267681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 5978711. -/
theorem cell4_meet : iter 45 27585298 = iter 45 248267681 := by
  decide +kernel
/-- Cell 5 at j = 1496: u = 3 + 1496*64 = 95747, B = 55150354, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 55150354 = 1 ∧ iter 110 496353185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55150354 ↔ P 496353185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 1180532. -/
theorem cell5_meet : iter 42 55150354 = iter 42 496353185 := by
  decide +kernel
/-- Cell 6 at j = 1496: u = 99 + 1496*128 = 191587, B = 110354194, arrivals 195/195. -/
theorem cell6_arrivals :
    iter 195 110354194 = 1 ∧ iter 195 993187745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110354194 ↔ P 993187745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 1966286. -/
theorem cell6_meet : iter 28 110354194 = iter 28 993187745 := by
  decide +kernel
/-- Cell 7 at j = 1496: u = 35 + 1496*256 = 383011, B = 220614418, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 220614418 = 1 ∧ iter 112 1985529761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220614418 ↔ P 1985529761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22086353. -/
theorem cell7_meet : iter 16 220614418 = iter 16 1985529761 := by
  decide +kernel
/-- Cell 8 at j = 1496: u = 419 + 1496*512 = 766371, B = 441429778, arrivals 189/189. -/
theorem cell8_arrivals :
    iter 189 441429778 = 1 ∧ iter 189 3972868001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441429778 ↔ P 3972868001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 33144617. -/
theorem cell8_meet : iter 18 441429778 = iter 18 3972868001 := by
  decide +kernel
/-- Cell 9 at j = 1496: u = 675 + 1496*1024 = 1532579, B = 882765586, arrivals 212/198. -/
theorem cell9_arrivals :
    iter 212 882765586 = 1 ∧ iter 198 7944890273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882765586 ↔ P 7944890273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 882765586 = iter 211 7944890273 := by
  decide +kernel
/-- Cell 10 at j = 1496: u = 163 + 1496*2048 = 3063971, B = 1764847378, arrivals 115/275. -/
theorem cell10_arrivals :
    iter 115 1764847378 = 1 ∧ iter 275 15883626401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1764847378 ↔ P 15883626401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 274, value 2. -/
theorem cell10_meet : iter 274 1764847378 = iter 274 15883626401 := by
  decide +kernel
/-- Cell 11 at j = 1496: u = 1187 + 1496*4096 = 6128803, B = 3530190610, arrivals 116/127. -/
theorem cell11_arrivals :
    iter 116 3530190610 = 1 ∧ iter 127 31771715489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3530190610 ↔ P 31771715489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3530190610 ≠ iter k 31771715489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1496: u = 7331 + 1496*8192 = 12262563, B = 7063236370, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 7063236370 = 1 ∧ iter 117 63569127329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7063236370 ↔ P 63569127329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 66521. -/
theorem cell12_meet : iter 69 7063236370 = iter 69 63569127329 := by
  decide +kernel
/-- Cell 13 at j = 1496: u = 3235 + 1496*16384 = 24513699, B = 14119890706, arrivals 148/175. -/
theorem cell13_arrivals :
    iter 148 14119890706 = 1 ∧ iter 175 127079016353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14119890706 ↔ P 127079016353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14119890706 ≠ iter k 127079016353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1496: u = 11427 + 1496*32768 = 49032355, B = 28242636562, arrivals 241/241. -/
theorem cell14_arrivals :
    iter 241 28242636562 = 1 ∧ iter 241 254183729057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28242636562 ↔ P 254183729057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 194555. -/
theorem cell14_meet : iter 117 28242636562 = iter 117 254183729057 := by
  decide +kernel
/-- Cell 16 at j = 1496: u = 27811 + 1496*131072 = 196111523, B = 112960237330, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 112960237330 = 1 ∧ iter 151 1016642135969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112960237330 ↔ P 1016642135969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 141519350. -/
theorem cell16_meet : iter 35 112960237330 = iter 35 1016642135969 := by
  decide +kernel
/-- Cell 17 at j = 1496: u = 224419 + 1496*262144 = 392391843, B = 226017701650, arrivals 160/198. -/
theorem cell17_arrivals :
    iter 160 226017701650 = 1 ∧ iter 198 2034159314849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226017701650 ↔ P 2034159314849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 226017701650 = iter 197 2034159314849 := by
  decide +kernel
/-- Cell 18 at j = 1496: u = 93347 + 1496*524288 = 784428195, B = 451830640402, arrivals 96/96. -/
theorem cell18_arrivals :
    iter 96 451830640402 = 1 ∧ iter 96 4066475763617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451830640402 ↔ P 4066475763617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 6296708. -/
theorem cell18_meet : iter 51 451830640402 = iter 51 4066475763617 := by
  decide +kernel
/-- Cell 28 at j = 1496: u = 409824419 + 1496*452984832 = 678075133091, B = 390571276660498, arrivals 250/269. -/
theorem cell28_arrivals :
    iter 250 390571276660498 = 1 ∧ iter 269 3515141489944481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390571276660498 ↔ P 3515141489944481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 390571276660498 ≠ iter k 3515141489944481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1496: [11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3530190610 ≠ iter k 31771715489 ∧
    iter k 14119890706 ≠ iter k 127079016353 ∧
    iter k 390571276660498 ≠ iter k 3515141489944481 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1496
