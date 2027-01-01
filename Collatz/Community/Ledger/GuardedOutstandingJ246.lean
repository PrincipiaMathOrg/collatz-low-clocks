set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 246.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 246, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 246 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 246.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ246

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










/-- Cell 0 at j = 246: u = 0 + 246*2 = 492, B = 283474, arrivals 88/226. -/
theorem cell0_arrivals :
    iter 88 283474 = 1 ∧ iter 226 2551265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283474 ↔ P 2551265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 225, value 2. -/
theorem cell0_meet : iter 225 283474 = iter 225 2551265 := by
  decide +kernel
/-- Cell 1 at j = 246: u = 1 + 246*4 = 985, B = 567442, arrivals 86/86. -/
theorem cell1_arrivals :
    iter 86 567442 = 1 ∧ iter 86 5106977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567442 ↔ P 5106977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 43193. -/
theorem cell1_meet : iter 37 567442 = iter 37 5106977 := by
  decide +kernel
/-- Cell 2 at j = 246: u = 7 + 246*8 = 1975, B = 1137682, arrivals 55/79. -/
theorem cell2_arrivals :
    iter 55 1137682 = 1 ∧ iter 79 10239137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137682 ↔ P 10239137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 2. -/
theorem cell2_meet : iter 78 1137682 = iter 78 10239137 := by
  decide +kernel
/-- Cell 3 at j = 246: u = 11 + 246*16 = 3947, B = 2273554, arrivals 145/91. -/
theorem cell3_arrivals :
    iter 145 2273554 = 1 ∧ iter 91 20461985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2273554 ↔ P 20461985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 2273554 = iter 144 20461985 := by
  decide +kernel
/-- Cell 4 at j = 246: u = 19 + 246*32 = 7891, B = 4545298, arrivals 89/127. -/
theorem cell4_arrivals :
    iter 89 4545298 = 1 ∧ iter 127 40907681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4545298 ↔ P 40907681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 4545298 = iter 126 40907681 := by
  decide +kernel
/-- Cell 5 at j = 246: u = 3 + 246*64 = 15747, B = 9070354, arrivals 90/166. -/
theorem cell5_arrivals :
    iter 90 9070354 = 1 ∧ iter 166 81633185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9070354 ↔ P 81633185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 9070354 = iter 165 81633185 := by
  decide +kernel
/-- Cell 6 at j = 246: u = 99 + 246*128 = 31587, B = 18194194, arrivals 281/121. -/
theorem cell6_arrivals :
    iter 281 18194194 = 1 ∧ iter 121 163747745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18194194 ↔ P 163747745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 280, value 2. -/
theorem cell6_meet : iter 280 18194194 = iter 280 163747745 := by
  decide +kernel
/-- Cell 7 at j = 246: u = 35 + 246*256 = 63011, B = 36294418, arrivals 84/168. -/
theorem cell7_arrivals :
    iter 84 36294418 = 1 ∧ iter 168 326649761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36294418 ↔ P 326649761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 36294418 = iter 167 326649761 := by
  decide +kernel
/-- Cell 8 at j = 246: u = 419 + 246*512 = 126371, B = 72789778, arrivals 169/234. -/
theorem cell8_arrivals :
    iter 169 72789778 = 1 ∧ iter 234 655108001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72789778 ↔ P 655108001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 72789778 ≠ iter k 655108001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 246: u = 675 + 246*1024 = 252579, B = 145485586, arrivals 124/170. -/
theorem cell9_arrivals :
    iter 124 145485586 = 1 ∧ iter 170 1309370273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145485586 ↔ P 1309370273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 145485586 = iter 169 1309370273 := by
  decide +kernel
/-- Cell 10 at j = 246: u = 163 + 246*2048 = 503971, B = 290287378, arrivals 144/144. -/
theorem cell10_arrivals :
    iter 144 290287378 = 1 ∧ iter 144 2612586401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290287378 ↔ P 2612586401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 62, value 349922. -/
theorem cell10_meet : iter 62 290287378 = iter 62 2612586401 := by
  decide +kernel
/-- Cell 11 at j = 246: u = 1187 + 246*4096 = 1008803, B = 581070610, arrivals 99/126. -/
theorem cell11_arrivals :
    iter 99 581070610 = 1 ∧ iter 126 5229635489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581070610 ↔ P 5229635489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 581070610 ≠ iter k 5229635489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 246: u = 7331 + 246*8192 = 2022563, B = 1164996370, arrivals 97/89. -/
theorem cell12_arrivals :
    iter 97 1164996370 = 1 ∧ iter 89 10484967329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164996370 ↔ P 10484967329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 2. -/
theorem cell12_meet : iter 96 1164996370 = iter 96 10484967329 := by
  decide +kernel
/-- Cell 13 at j = 246: u = 3235 + 246*16384 = 4033699, B = 2323410706, arrivals 101/128. -/
theorem cell13_arrivals :
    iter 101 2323410706 = 1 ∧ iter 128 20910696353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2323410706 ↔ P 20910696353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2323410706 ≠ iter k 20910696353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 246: u = 11427 + 246*32768 = 8072355, B = 4649676562, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 4649676562 = 1 ∧ iter 129 41847089057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4649676562 ↔ P 41847089057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 20. -/
theorem cell14_meet : iter 123 4649676562 = iter 123 41847089057 := by
  decide +kernel
/-- Cell 16 at j = 246: u = 27811 + 246*131072 = 32271523, B = 18588397330, arrivals 131/169. -/
theorem cell16_arrivals :
    iter 131 18588397330 = 1 ∧ iter 169 167295575969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18588397330 ↔ P 167295575969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 18588397330 = iter 168 167295575969 := by
  decide +kernel
/-- Cell 17 at j = 246: u = 224419 + 246*262144 = 64711843, B = 37274021650, arrivals 159/170. -/
theorem cell17_arrivals :
    iter 159 37274021650 = 1 ∧ iter 170 335466194849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37274021650 ↔ P 335466194849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 37274021650 ≠ iter k 335466194849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 246: u = 93347 + 246*524288 = 129068195, B = 74343280402, arrivals 225/133. -/
theorem cell18_arrivals :
    iter 225 74343280402 = 1 ∧ iter 133 669089523617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74343280402 ↔ P 669089523617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 74343280402 = iter 224 669089523617 := by
  decide +kernel
/-- Cell 28 at j = 246: u = 409824419 + 246*452984832 = 111844093091, B = 64422197620498, arrivals 211/192. -/
theorem cell28_arrivals :
    iter 211 64422197620498 = 1 ∧ iter 192 579799778584481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64422197620498 ↔ P 579799778584481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 64422197620498 ≠ iter k 579799778584481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 246: [8, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 72789778 ≠ iter k 655108001 ∧
    iter k 581070610 ≠ iter k 5229635489 ∧
    iter k 2323410706 ≠ iter k 20910696353 ∧
    iter k 37274021650 ≠ iter k 335466194849 ∧
    iter k 64422197620498 ≠ iter k 579799778584481 :=
  ⟨cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ246
