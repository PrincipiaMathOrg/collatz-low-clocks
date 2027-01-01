set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4181.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4181, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4181 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4181.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4181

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










/-- Cell 0 at j = 4181: u = 0 + 4181*2 = 8362, B = 4816594, arrivals 154/238. -/
theorem cell0_arrivals :
    iter 154 4816594 = 1 ∧ iter 238 43349345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4816594 ↔ P 43349345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 237, value 2. -/
theorem cell0_meet : iter 237 4816594 = iter 237 43349345 := by
  decide +kernel
/-- Cell 1 at j = 4181: u = 1 + 4181*4 = 16725, B = 9633682, arrivals 66/155. -/
theorem cell1_arrivals :
    iter 66 9633682 = 1 ∧ iter 155 86703137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9633682 ↔ P 86703137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9633682 ≠ iter k 86703137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4181: u = 7 + 4181*8 = 33455, B = 19270162, arrivals 67/99. -/
theorem cell2_arrivals :
    iter 67 19270162 = 1 ∧ iter 99 173431457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19270162 ↔ P 173431457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 2. -/
theorem cell2_meet : iter 98 19270162 = iter 98 173431457 := by
  decide +kernel
/-- Cell 3 at j = 4181: u = 11 + 4181*16 = 66907, B = 38538514, arrivals 157/138. -/
theorem cell3_arrivals :
    iter 157 38538514 = 1 ∧ iter 138 346846625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38538514 ↔ P 346846625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38538514 ≠ iter k 346846625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4181: u = 19 + 4181*32 = 133811, B = 77075218, arrivals 69/104. -/
theorem cell4_arrivals :
    iter 69 77075218 = 1 ∧ iter 104 693676961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77075218 ↔ P 693676961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77075218 ≠ iter k 693676961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4181: u = 3 + 4181*64 = 267587, B = 154130194, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 154130194 = 1 ∧ iter 140 1387171745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154130194 ↔ P 1387171745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 7742. -/
theorem cell5_meet : iter 65 154130194 = iter 65 1387171745 := by
  decide +kernel
/-- Cell 6 at j = 4181: u = 99 + 4181*128 = 535267, B = 308313874, arrivals 103/106. -/
theorem cell6_arrivals :
    iter 103 308313874 = 1 ∧ iter 106 2774824865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308313874 ↔ P 2774824865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 308313874 ≠ iter k 2774824865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4181: u = 35 + 4181*256 = 1070371, B = 616533778, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 616533778 = 1 ∧ iter 161 5548804001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616533778 ↔ P 5548804001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 5492684. -/
theorem cell7_meet : iter 29 616533778 = iter 29 5548804001 := by
  decide +kernel
/-- Cell 8 at j = 4181: u = 419 + 4181*512 = 2141091, B = 1233268498, arrivals 124/105. -/
theorem cell8_arrivals :
    iter 124 1233268498 = 1 ∧ iter 105 11099416481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233268498 ↔ P 11099416481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1233268498 ≠ iter k 11099416481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4181: u = 675 + 4181*1024 = 4282019, B = 2466443026, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 2466443026 = 1 ∧ iter 106 22197987233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2466443026 ↔ P 22197987233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 52085279. -/
theorem cell9_meet : iter 23 2466443026 = iter 23 22197987233 := by
  decide +kernel
/-- Cell 10 at j = 4181: u = 163 + 4181*2048 = 8562851, B = 4932202258, arrivals 202/202. -/
theorem cell10_arrivals :
    iter 202 4932202258 = 1 ∧ iter 202 44389820321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4932202258 ↔ P 44389820321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 100215812. -/
theorem cell10_meet : iter 50 4932202258 = iter 50 44389820321 := by
  decide +kernel
/-- Cell 11 at j = 4181: u = 1187 + 4181*4096 = 17126563, B = 9864900370, arrivals 173/108. -/
theorem cell11_arrivals :
    iter 173 9864900370 = 1 ∧ iter 108 88784103329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9864900370 ↔ P 88784103329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9864900370 ≠ iter k 88784103329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4181: u = 7331 + 4181*8192 = 34258083, B = 19732655890, arrivals 139/250. -/
theorem cell12_arrivals :
    iter 139 19732655890 = 1 ∧ iter 250 177593903009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19732655890 ↔ P 177593903009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19732655890 ≠ iter k 177593903009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4181: u = 3235 + 4181*16384 = 68504739, B = 39458729746, arrivals 110/167. -/
theorem cell13_arrivals :
    iter 110 39458729746 = 1 ∧ iter 167 355128567713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39458729746 ↔ P 355128567713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39458729746 ≠ iter k 355128567713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4181: u = 11427 + 4181*32768 = 137014435, B = 78920314642, arrivals 206/149. -/
theorem cell14_arrivals :
    iter 206 78920314642 = 1 ∧ iter 149 710282831777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78920314642 ↔ P 710282831777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78920314642 ≠ iter k 710282831777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4181: u = 27811 + 4181*131072 = 548039843, B = 315670949650, arrivals 254/151. -/
theorem cell16_arrivals :
    iter 254 315670949650 = 1 ∧ iter 151 2841038546849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315670949650 ↔ P 2841038546849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 315670949650 ≠ iter k 2841038546849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4181: u = 224419 + 4181*262144 = 1096248483, B = 631439126290, arrivals 144/133. -/
theorem cell17_arrivals :
    iter 144 631439126290 = 1 ∧ iter 133 5682952136609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631439126290 ↔ P 5682952136609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 631439126290 ≠ iter k 5682952136609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4181: u = 93347 + 4181*524288 = 2192141475, B = 1262673489682, arrivals 153/256. -/
theorem cell18_arrivals :
    iter 153 1262673489682 = 1 ∧ iter 256 11364061407137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262673489682 ↔ P 11364061407137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1262673489682 ≠ iter k 11364061407137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4181: u = 409824419 + 4181*452984832 = 1894339407011, B = 1091139498438418, arrivals 261/188. -/
theorem cell28_arrivals :
    iter 261 1091139498438418 = 1 ∧ iter 188 9820255485945761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091139498438418 ↔ P 9820255485945761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1091139498438418 ≠ iter k 9820255485945761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 4181: [1, 3, 4, 6, 8, 11, 12, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9633682 ≠ iter k 86703137 ∧
    iter k 38538514 ≠ iter k 346846625 ∧
    iter k 77075218 ≠ iter k 693676961 ∧
    iter k 308313874 ≠ iter k 2774824865 ∧
    iter k 1233268498 ≠ iter k 11099416481 ∧
    iter k 9864900370 ≠ iter k 88784103329 ∧
    iter k 19732655890 ≠ iter k 177593903009 ∧
    iter k 39458729746 ≠ iter k 355128567713 ∧
    iter k 78920314642 ≠ iter k 710282831777 ∧
    iter k 315670949650 ≠ iter k 2841038546849 ∧
    iter k 631439126290 ≠ iter k 5682952136609 ∧
    iter k 1262673489682 ≠ iter k 11364061407137 ∧
    iter k 1091139498438418 ≠ iter k 9820255485945761 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4181
