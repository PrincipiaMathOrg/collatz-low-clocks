set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1773.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1773, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1773 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1773.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1773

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










/-- Cell 0 at j = 1773: u = 0 + 1773*2 = 3546, B = 2042578, arrivals 72/148. -/
theorem cell0_arrivals :
    iter 72 2042578 = 1 ∧ iter 148 18383201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2042578 ↔ P 18383201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2042578 = iter 147 18383201 := by
  decide +kernel
/-- Cell 1 at j = 1773: u = 1 + 1773*4 = 7093, B = 4085650, arrivals 141/141. -/
theorem cell1_arrivals :
    iter 141 4085650 = 1 ∧ iter 141 36770849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4085650 ↔ P 36770849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 218396. -/
theorem cell1_meet : iter 28 4085650 = iter 28 36770849 := by
  decide +kernel
/-- Cell 2 at j = 1773: u = 7 + 1773*8 = 14191, B = 8174098, arrivals 150/150. -/
theorem cell2_arrivals :
    iter 150 8174098 = 1 ∧ iter 150 73566881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8174098 ↔ P 73566881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 974. -/
theorem cell2_meet : iter 59 8174098 = iter 59 73566881 := by
  decide +kernel
/-- Cell 3 at j = 1773: u = 11 + 1773*16 = 28379, B = 16346386, arrivals 197/113. -/
theorem cell3_arrivals :
    iter 197 16346386 = 1 ∧ iter 113 147117473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16346386 ↔ P 147117473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 196, value 2. -/
theorem cell3_meet : iter 196 16346386 = iter 196 147117473 := by
  decide +kernel
/-- Cell 4 at j = 1773: u = 19 + 1773*32 = 56755, B = 32690962, arrivals 76/152. -/
theorem cell4_arrivals :
    iter 76 32690962 = 1 ∧ iter 152 294218657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32690962 ↔ P 294218657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 32690962 = iter 151 294218657 := by
  decide +kernel
/-- Cell 5 at j = 1773: u = 3 + 1773*64 = 113475, B = 65361682, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 65361682 = 1 ∧ iter 115 588255137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65361682 ↔ P 588255137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 2210942. -/
theorem cell5_meet : iter 35 65361682 = iter 35 588255137 := by
  decide +kernel
/-- Cell 6 at j = 1773: u = 99 + 1773*128 = 227043, B = 130776850, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 130776850 = 1 ∧ iter 127 1176991649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130776850 ↔ P 1176991649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 13981052. -/
theorem cell6_meet : iter 27 130776850 = iter 27 1176991649 := by
  decide +kernel
/-- Cell 7 at j = 1773: u = 35 + 1773*256 = 453923, B = 261459730, arrivals 201/117. -/
theorem cell7_arrivals :
    iter 201 261459730 = 1 ∧ iter 117 2353137569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261459730 ↔ P 2353137569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 261459730 = iter 200 2353137569 := by
  decide +kernel
/-- Cell 8 at j = 1773: u = 419 + 1773*512 = 908195, B = 523120402, arrivals 167/129. -/
theorem cell8_arrivals :
    iter 167 523120402 = 1 ∧ iter 129 4708083617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523120402 ↔ P 4708083617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 166, value 2. -/
theorem cell8_meet : iter 166 523120402 = iter 166 4708083617 := by
  decide +kernel
/-- Cell 9 at j = 1773: u = 675 + 1773*1024 = 1816227, B = 1046146834, arrivals 195/157. -/
theorem cell9_arrivals :
    iter 195 1046146834 = 1 ∧ iter 157 9415321505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046146834 ↔ P 9415321505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 1046146834 = iter 194 9415321505 := by
  decide +kernel
/-- Cell 10 at j = 1773: u = 163 + 1773*2048 = 3631267, B = 2091609874, arrivals 120/139. -/
theorem cell10_arrivals :
    iter 120 2091609874 = 1 ∧ iter 139 18824488865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2091609874 ↔ P 18824488865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2091609874 ≠ iter k 18824488865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1773: u = 1187 + 1773*4096 = 7263395, B = 4183715602, arrivals 281/159. -/
theorem cell11_arrivals :
    iter 281 4183715602 = 1 ∧ iter 159 37653440417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4183715602 ↔ P 37653440417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 280, value 2. -/
theorem cell11_meet : iter 280 4183715602 = iter 280 37653440417 := by
  decide +kernel
/-- Cell 12 at j = 1773: u = 7331 + 1773*8192 = 14531747, B = 8370286354, arrivals 152/206. -/
theorem cell12_arrivals :
    iter 152 8370286354 = 1 ∧ iter 206 75332577185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8370286354 ↔ P 75332577185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8370286354 = iter 205 75332577185 := by
  decide +kernel
/-- Cell 13 at j = 1773: u = 3235 + 1773*16384 = 29052067, B = 16733990674, arrivals 172/123. -/
theorem cell13_arrivals :
    iter 172 16733990674 = 1 ∧ iter 123 150605916065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16733990674 ↔ P 150605916065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16733990674 ≠ iter k 150605916065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1773: u = 11427 + 1773*32768 = 58109091, B = 33470836498, arrivals 227/200. -/
theorem cell14_arrivals :
    iter 227 33470836498 = 1 ∧ iter 200 301237528481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33470836498 ↔ P 301237528481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33470836498 ≠ iter k 301237528481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1773: u = 27811 + 1773*131072 = 232418467, B = 133873037074, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 133873037074 = 1 ∧ iter 137 1204857333665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133873037074 ↔ P 1204857333665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 37270982. -/
theorem cell16_meet : iter 34 133873037074 = iter 34 1204857333665 := by
  decide +kernel
/-- Cell 17 at j = 1773: u = 224419 + 1773*262144 = 465005731, B = 267843301138, arrivals 92/249. -/
theorem cell17_arrivals :
    iter 92 267843301138 = 1 ∧ iter 249 2410589710241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267843301138 ↔ P 2410589710241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 267843301138 ≠ iter k 2410589710241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1773: u = 93347 + 1773*524288 = 929655971, B = 535481839378, arrivals 250/250. -/
theorem cell18_arrivals :
    iter 250 535481839378 = 1 ∧ iter 250 4819336554401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535481839378 ↔ P 4819336554401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 7564286. -/
theorem cell18_meet : iter 70 535481839378 = iter 70 4819336554401 := by
  decide +kernel
/-- Cell 28 at j = 1773: u = 409824419 + 1773*452984832 = 803551931555, B = 462845912575762, arrivals 209/190. -/
theorem cell28_arrivals :
    iter 209 462845912575762 = 1 ∧ iter 190 4165613213181857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462845912575762 ↔ P 4165613213181857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 462845912575762 ≠ iter k 4165613213181857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1773: [10, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2091609874 ≠ iter k 18824488865 ∧
    iter k 16733990674 ≠ iter k 150605916065 ∧
    iter k 33470836498 ≠ iter k 301237528481 ∧
    iter k 267843301138 ≠ iter k 2410589710241 ∧
    iter k 462845912575762 ≠ iter k 4165613213181857 :=
  ⟨cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1773
