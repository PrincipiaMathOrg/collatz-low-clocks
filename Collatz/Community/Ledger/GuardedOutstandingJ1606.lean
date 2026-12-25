set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1606.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1606, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1606 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1606.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1606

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










/-- Cell 0 at j = 1606: u = 0 + 1606*2 = 3212, B = 1850194, arrivals 132/132. -/
theorem cell0_arrivals :
    iter 132 1850194 = 1 ∧ iter 132 16651745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1850194 ↔ P 16651745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 156287. -/
theorem cell0_meet : iter 21 1850194 = iter 21 16651745 := by
  decide +kernel
/-- Cell 1 at j = 1606: u = 1 + 1606*4 = 6425, B = 3700882, arrivals 76/141. -/
theorem cell1_arrivals :
    iter 76 3700882 = 1 ∧ iter 141 33307937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3700882 ↔ P 33307937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3700882 ≠ iter k 33307937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1606: u = 7 + 1606*8 = 12855, B = 7404562, arrivals 110/96. -/
theorem cell2_arrivals :
    iter 110 7404562 = 1 ∧ iter 96 66641057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7404562 ↔ P 66641057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 7404562 = iter 109 66641057 := by
  decide +kernel
/-- Cell 3 at j = 1606: u = 11 + 1606*16 = 25707, B = 14807314, arrivals 97/143. -/
theorem cell3_arrivals :
    iter 97 14807314 = 1 ∧ iter 143 133265825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14807314 ↔ P 133265825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 14807314 = iter 142 133265825 := by
  decide +kernel
/-- Cell 4 at j = 1606: u = 19 + 1606*32 = 51411, B = 29612818, arrivals 136/144. -/
theorem cell4_arrivals :
    iter 136 29612818 = 1 ∧ iter 144 266515361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29612818 ↔ P 266515361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 29612818 = iter 143 266515361 := by
  decide +kernel
/-- Cell 5 at j = 1606: u = 3 + 1606*64 = 102787, B = 59205394, arrivals 113/145. -/
theorem cell5_arrivals :
    iter 113 59205394 = 1 ∧ iter 145 532848545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59205394 ↔ P 532848545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 59205394 = iter 144 532848545 := by
  decide +kernel
/-- Cell 6 at j = 1606: u = 99 + 1606*128 = 205667, B = 118464274, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 118464274 = 1 ∧ iter 138 1066178465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118464274 ↔ P 1066178465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 58, value 28208. -/
theorem cell6_meet : iter 58 118464274 = iter 58 1066178465 := by
  decide +kernel
/-- Cell 7 at j = 1606: u = 35 + 1606*256 = 411171, B = 236834578, arrivals 169/101. -/
theorem cell7_arrivals :
    iter 169 236834578 = 1 ∧ iter 101 2131511201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236834578 ↔ P 2131511201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 168, value 2. -/
theorem cell7_meet : iter 168 236834578 = iter 168 2131511201 := by
  decide +kernel
/-- Cell 8 at j = 1606: u = 419 + 1606*512 = 822691, B = 473870098, arrivals 116/102. -/
theorem cell8_arrivals :
    iter 116 473870098 = 1 ∧ iter 102 4264830881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473870098 ↔ P 4264830881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 115, value 2. -/
theorem cell8_meet : iter 115 473870098 = iter 115 4264830881 := by
  decide +kernel
/-- Cell 9 at j = 1606: u = 675 + 1606*1024 = 1645219, B = 947646226, arrivals 84/225. -/
theorem cell9_arrivals :
    iter 84 947646226 = 1 ∧ iter 225 8528816033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947646226 ↔ P 8528816033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 947646226 ≠ iter k 8528816033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1606: u = 163 + 1606*2048 = 3289251, B = 1894608658, arrivals 150/172. -/
theorem cell10_arrivals :
    iter 150 1894608658 = 1 ∧ iter 172 17051477921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1894608658 ↔ P 17051477921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1894608658 = iter 171 17051477921 := by
  decide +kernel
/-- Cell 11 at j = 1606: u = 1187 + 1606*4096 = 6579363, B = 3789713170, arrivals 254/151. -/
theorem cell11_arrivals :
    iter 254 3789713170 = 1 ∧ iter 151 34107418529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3789713170 ↔ P 34107418529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3789713170 ≠ iter k 34107418529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1606: u = 7331 + 1606*8192 = 13163683, B = 7582281490, arrivals 217/120. -/
theorem cell12_arrivals :
    iter 217 7582281490 = 1 ∧ iter 120 68240533409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7582281490 ↔ P 68240533409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7582281490 ≠ iter k 68240533409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1606: u = 3235 + 1606*16384 = 26315939, B = 15157980946, arrivals 153/137. -/
theorem cell13_arrivals :
    iter 153 15157980946 = 1 ∧ iter 137 136421828513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15157980946 ↔ P 136421828513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 2. -/
theorem cell13_meet : iter 152 15157980946 = iter 152 136421828513 := by
  decide +kernel
/-- Cell 14 at j = 1606: u = 11427 + 1606*32768 = 52636835, B = 30318817042, arrivals 138/173. -/
theorem cell14_arrivals :
    iter 138 30318817042 = 1 ∧ iter 173 272869353377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30318817042 ↔ P 272869353377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30318817042 ≠ iter k 272869353377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1606: u = 27811 + 1606*131072 = 210529443, B = 121264959250, arrivals 213/213. -/
theorem cell16_arrivals :
    iter 213 121264959250 = 1 ∧ iter 213 1091384633249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121264959250 ↔ P 1091384633249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 45628577. -/
theorem cell16_meet : iter 51 121264959250 = iter 51 1091384633249 := by
  decide +kernel
/-- Cell 17 at j = 1606: u = 224419 + 1606*262144 = 421227683, B = 242627145490, arrivals 92/233. -/
theorem cell17_arrivals :
    iter 92 242627145490 = 1 ∧ iter 233 2183644309409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242627145490 ↔ P 2183644309409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 242627145490 ≠ iter k 2183644309409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1606: u = 93347 + 1606*524288 = 842099875, B = 485049528082, arrivals 223/177. -/
theorem cell18_arrivals :
    iter 223 485049528082 = 1 ∧ iter 177 4365445752737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485049528082 ↔ P 4365445752737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 485049528082 = iter 222 4365445752737 := by
  decide +kernel
/-- Cell 28 at j = 1606: u = 409824419 + 1606*452984832 = 727903464611, B = 419272395616018, arrivals 147/323. -/
theorem cell28_arrivals :
    iter 147 419272395616018 = 1 ∧ iter 323 3773451560544161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419272395616018 ↔ P 3773451560544161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 322, value 2. -/
theorem cell28_meet : iter 322 419272395616018 = iter 322 3773451560544161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1606: [1, 9, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3700882 ≠ iter k 33307937 ∧
    iter k 947646226 ≠ iter k 8528816033 ∧
    iter k 3789713170 ≠ iter k 34107418529 ∧
    iter k 7582281490 ≠ iter k 68240533409 ∧
    iter k 30318817042 ≠ iter k 272869353377 ∧
    iter k 242627145490 ≠ iter k 2183644309409 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1606
