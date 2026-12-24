set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2523.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2523, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2523 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2523.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2523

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










/-- Cell 0 at j = 2523: u = 0 + 2523*2 = 5046, B = 2906578, arrivals 74/139. -/
theorem cell0_arrivals :
    iter 74 2906578 = 1 ∧ iter 139 26159201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2906578 ↔ P 26159201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2906578 ≠ iter k 26159201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2523: u = 1 + 2523*4 = 10093, B = 5813650, arrivals 67/224. -/
theorem cell1_arrivals :
    iter 67 5813650 = 1 ∧ iter 224 52322849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5813650 ↔ P 52322849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5813650 ≠ iter k 52322849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2523: u = 7 + 2523*8 = 20191, B = 11630098, arrivals 103/68. -/
theorem cell2_arrivals :
    iter 103 11630098 = 1 ∧ iter 68 104670881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11630098 ↔ P 104670881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11630098 ≠ iter k 104670881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2523: u = 11 + 2523*16 = 40379, B = 23258386, arrivals 115/207. -/
theorem cell3_arrivals :
    iter 115 23258386 = 1 ∧ iter 207 209325473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23258386 ↔ P 209325473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 206, value 2. -/
theorem cell3_meet : iter 206 23258386 = iter 206 209325473 := by
  decide +kernel
/-- Cell 4 at j = 2523: u = 19 + 2523*32 = 80755, B = 46514962, arrivals 116/124. -/
theorem cell4_arrivals :
    iter 116 46514962 = 1 ∧ iter 124 418634657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46514962 ↔ P 418634657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 46514962 = iter 123 418634657 := by
  decide +kernel
/-- Cell 5 at j = 2523: u = 3 + 2523*64 = 161475, B = 93009682, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 93009682 = 1 ∧ iter 144 837087137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93009682 ↔ P 837087137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 20. -/
theorem cell5_meet : iter 138 93009682 = iter 138 837087137 := by
  decide +kernel
/-- Cell 6 at j = 2523: u = 99 + 2523*128 = 323043, B = 186072850, arrivals 183/91. -/
theorem cell6_arrivals :
    iter 183 186072850 = 1 ∧ iter 91 1674655649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186072850 ↔ P 1674655649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 186072850 = iter 182 1674655649 := by
  decide +kernel
/-- Cell 7 at j = 2523: u = 35 + 2523*256 = 645923, B = 372051730, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 372051730 = 1 ∧ iter 146 3348465569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372051730 ↔ P 3348465569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 424268705. -/
theorem cell7_meet : iter 22 372051730 = iter 22 3348465569 := by
  decide +kernel
/-- Cell 8 at j = 2523: u = 419 + 2523*512 = 1292195, B = 744304402, arrivals 109/158. -/
theorem cell8_arrivals :
    iter 109 744304402 = 1 ∧ iter 158 6698739617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744304402 ↔ P 6698739617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 744304402 ≠ iter k 6698739617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2523: u = 675 + 2523*1024 = 2584227, B = 1488514834, arrivals 83/232. -/
theorem cell9_arrivals :
    iter 83 1488514834 = 1 ∧ iter 232 13396633505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1488514834 ↔ P 13396633505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1488514834 ≠ iter k 13396633505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2523: u = 163 + 2523*2048 = 5167267, B = 2976345874, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 2976345874 = 1 ∧ iter 111 26787112865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2976345874 ↔ P 26787112865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 11. -/
theorem cell10_meet : iter 101 2976345874 = iter 101 26787112865 := by
  decide +kernel
/-- Cell 11 at j = 2523: u = 1187 + 2523*4096 = 10335395, B = 5953187602, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 5953187602 = 1 ∧ iter 150 53578688417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5953187602 ↔ P 53578688417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 89, value 767189. -/
theorem cell11_meet : iter 89 5953187602 = iter 89 53578688417 := by
  decide +kernel
/-- Cell 12 at j = 2523: u = 7331 + 2523*8192 = 20675747, B = 11909230354, arrivals 151/151. -/
theorem cell12_arrivals :
    iter 151 11909230354 = 1 ∧ iter 151 107183073185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11909230354 ↔ P 107183073185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 63, value 21533600. -/
theorem cell12_meet : iter 63 11909230354 = iter 63 107183073185 := by
  decide +kernel
/-- Cell 13 at j = 2523: u = 3235 + 2523*16384 = 41340067, B = 23811878674, arrivals 133/190. -/
theorem cell13_arrivals :
    iter 133 23811878674 = 1 ∧ iter 190 214306908065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23811878674 ↔ P 214306908065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23811878674 ≠ iter k 214306908065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2523: u = 11427 + 2523*32768 = 82685091, B = 47626612498, arrivals 115/164. -/
theorem cell14_arrivals :
    iter 115 47626612498 = 1 ∧ iter 164 428639512481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47626612498 ↔ P 428639512481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47626612498 ≠ iter k 428639512481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2523: u = 27811 + 2523*131072 = 330722467, B = 190496141074, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 190496141074 = 1 ∧ iter 163 1714465269665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190496141074 ↔ P 1714465269665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 377138927. -/
theorem cell16_meet : iter 28 190496141074 = iter 28 1714465269665 := by
  decide +kernel
/-- Cell 17 at j = 2523: u = 224419 + 2523*262144 = 661613731, B = 381089509138, arrivals 137/259. -/
theorem cell17_arrivals :
    iter 137 381089509138 = 1 ∧ iter 259 3429805582241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381089509138 ↔ P 3429805582241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 381089509138 = iter 258 3429805582241 := by
  decide +kernel
/-- Cell 18 at j = 2523: u = 93347 + 2523*524288 = 1322871971, B = 761974255378, arrivals 119/195. -/
theorem cell18_arrivals :
    iter 119 761974255378 = 1 ∧ iter 195 6857768298401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761974255378 ↔ P 6857768298401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 761974255378 = iter 194 6857768298401 := by
  decide +kernel
/-- Cell 28 at j = 2523: u = 409824419 + 2523*452984832 = 1143290555555, B = 658535359999762, arrivals 173/265. -/
theorem cell28_arrivals :
    iter 173 658535359999762 = 1 ∧ iter 265 5926818239997857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658535359999762 ↔ P 5926818239997857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 658535359999762 = iter 264 5926818239997857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2523: [0, 1, 2, 8, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2906578 ≠ iter k 26159201 ∧
    iter k 5813650 ≠ iter k 52322849 ∧
    iter k 11630098 ≠ iter k 104670881 ∧
    iter k 744304402 ≠ iter k 6698739617 ∧
    iter k 1488514834 ≠ iter k 13396633505 ∧
    iter k 23811878674 ≠ iter k 214306908065 ∧
    iter k 47626612498 ≠ iter k 428639512481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2523
