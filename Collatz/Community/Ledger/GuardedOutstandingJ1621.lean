set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1621.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1621, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1621 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1621.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1621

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










/-- Cell 0 at j = 1621: u = 0 + 1621*2 = 3242, B = 1867474, arrivals 67/151. -/
theorem cell0_arrivals :
    iter 67 1867474 = 1 ∧ iter 151 16807265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1867474 ↔ P 16807265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1867474 = iter 150 16807265 := by
  decide +kernel
/-- Cell 1 at j = 1621: u = 1 + 1621*4 = 6485, B = 3735442, arrivals 106/90. -/
theorem cell1_arrivals :
    iter 106 3735442 = 1 ∧ iter 90 33618977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3735442 ↔ P 33618977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3735442 = iter 105 33618977 := by
  decide +kernel
/-- Cell 2 at j = 1621: u = 7 + 1621*8 = 12975, B = 7473682, arrivals 69/123. -/
theorem cell2_arrivals :
    iter 69 7473682 = 1 ∧ iter 123 67263137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7473682 ↔ P 67263137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 7473682 = iter 122 67263137 := by
  decide +kernel
/-- Cell 3 at j = 1621: u = 11 + 1621*16 = 25947, B = 14945554, arrivals 108/181. -/
theorem cell3_arrivals :
    iter 108 14945554 = 1 ∧ iter 181 134509985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14945554 ↔ P 134509985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14945554 ≠ iter k 134509985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1621: u = 19 + 1621*32 = 51891, B = 29889298, arrivals 71/177. -/
theorem cell4_arrivals :
    iter 71 29889298 = 1 ∧ iter 177 269003681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29889298 ↔ P 269003681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 29889298 = iter 176 269003681 := by
  decide +kernel
/-- Cell 5 at j = 1621: u = 3 + 1621*64 = 103747, B = 59758354, arrivals 118/94. -/
theorem cell5_arrivals :
    iter 118 59758354 = 1 ∧ iter 94 537825185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59758354 ↔ P 537825185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 59758354 = iter 117 537825185 := by
  decide +kernel
/-- Cell 6 at j = 1621: u = 99 + 1621*128 = 207587, B = 119570194, arrivals 95/73. -/
theorem cell6_arrivals :
    iter 95 119570194 = 1 ∧ iter 73 1076131745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119570194 ↔ P 1076131745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 2. -/
theorem cell6_meet : iter 94 119570194 = iter 94 1076131745 := by
  decide +kernel
/-- Cell 7 at j = 1621: u = 35 + 1621*256 = 415011, B = 239046418, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 239046418 = 1 ∧ iter 120 2151417761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239046418 ↔ P 2151417761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 576308. -/
theorem cell7_meet : iter 61 239046418 = iter 61 2151417761 := by
  decide +kernel
/-- Cell 8 at j = 1621: u = 419 + 1621*512 = 830371, B = 478293778, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 478293778 = 1 ∧ iter 97 4304644001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478293778 ↔ P 4304644001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 64, value 5339. -/
theorem cell8_meet : iter 64 478293778 = iter 64 4304644001 := by
  decide +kernel
/-- Cell 9 at j = 1621: u = 675 + 1621*1024 = 1660579, B = 956493586, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 956493586 = 1 ∧ iter 187 8608442273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956493586 ↔ P 8608442273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 20198819. -/
theorem cell9_meet : iter 23 956493586 = iter 23 8608442273 := by
  decide +kernel
/-- Cell 10 at j = 1621: u = 163 + 1621*2048 = 3319971, B = 1912303378, arrivals 267/183. -/
theorem cell10_arrivals :
    iter 267 1912303378 = 1 ∧ iter 183 17210730401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1912303378 ↔ P 17210730401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 266, value 2. -/
theorem cell10_meet : iter 266 1912303378 = iter 266 17210730401 := by
  decide +kernel
/-- Cell 11 at j = 1621: u = 1187 + 1621*4096 = 6640803, B = 3825102610, arrivals 181/105. -/
theorem cell11_arrivals :
    iter 181 3825102610 = 1 ∧ iter 105 34425923489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3825102610 ↔ P 34425923489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3825102610 = iter 180 34425923489 := by
  decide +kernel
/-- Cell 12 at j = 1621: u = 7331 + 1621*8192 = 13286563, B = 7653060370, arrivals 182/274. -/
theorem cell12_arrivals :
    iter 182 7653060370 = 1 ∧ iter 274 68877543329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7653060370 ↔ P 68877543329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 273, value 2. -/
theorem cell12_meet : iter 273 7653060370 = iter 273 68877543329 := by
  decide +kernel
/-- Cell 13 at j = 1621: u = 3235 + 1621*16384 = 26561699, B = 15299538706, arrivals 118/191. -/
theorem cell13_arrivals :
    iter 118 15299538706 = 1 ∧ iter 191 137695848353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15299538706 ↔ P 137695848353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15299538706 ≠ iter k 137695848353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1621: u = 11427 + 1621*32768 = 53128355, B = 30601932562, arrivals 103/173. -/
theorem cell14_arrivals :
    iter 103 30601932562 = 1 ∧ iter 173 275417393057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30601932562 ↔ P 275417393057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 30601932562 = iter 172 275417393057 := by
  decide +kernel
/-- Cell 16 at j = 1621: u = 27811 + 1621*131072 = 212495523, B = 122397421330, arrivals 175/194. -/
theorem cell16_arrivals :
    iter 175 122397421330 = 1 ∧ iter 194 1101576791969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122397421330 ↔ P 1101576791969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122397421330 ≠ iter k 1101576791969 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1621: u = 224419 + 1621*262144 = 425159843, B = 244892069650, arrivals 233/195. -/
theorem cell17_arrivals :
    iter 233 244892069650 = 1 ∧ iter 195 2204028626849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244892069650 ↔ P 2204028626849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 232, value 2. -/
theorem cell17_meet : iter 232 244892069650 = iter 232 2204028626849 := by
  decide +kernel
/-- Cell 18 at j = 1621: u = 93347 + 1621*524288 = 849964195, B = 489579376402, arrivals 207/234. -/
theorem cell18_arrivals :
    iter 207 489579376402 = 1 ∧ iter 234 4406214387617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489579376402 ↔ P 4406214387617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 489579376402 ≠ iter k 4406214387617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1621: u = 409824419 + 1621*452984832 = 734698237091, B = 423186184564498, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 423186184564498 = 1 ∧ iter 196 3808675661080481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423186184564498 ↔ P 3808675661080481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 41937908780. -/
theorem cell28_meet : iter 45 423186184564498 = iter 45 3808675661080481 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1621: [3, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14945554 ≠ iter k 134509985 ∧
    iter k 15299538706 ≠ iter k 137695848353 ∧
    iter k 122397421330 ≠ iter k 1101576791969 ∧
    iter k 489579376402 ≠ iter k 4406214387617 :=
  ⟨cell3_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1621
