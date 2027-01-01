set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2181.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2181, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2181 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2181.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2181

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










/-- Cell 0 at j = 2181: u = 0 + 2181*2 = 4362, B = 2512594, arrivals 104/115. -/
theorem cell0_arrivals :
    iter 104 2512594 = 1 ∧ iter 115 22613345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2512594 ↔ P 22613345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2512594 ≠ iter k 22613345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2181: u = 1 + 2181*4 = 8725, B = 5025682, arrivals 78/181. -/
theorem cell1_arrivals :
    iter 78 5025682 = 1 ∧ iter 181 45231137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5025682 ↔ P 45231137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5025682 ≠ iter k 45231137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2181: u = 7 + 2181*8 = 17455, B = 10054162, arrivals 136/79. -/
theorem cell2_arrivals :
    iter 136 10054162 = 1 ∧ iter 79 90487457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10054162 ↔ P 90487457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10054162 ≠ iter k 90487457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2181: u = 11 + 2181*16 = 34907, B = 20106514, arrivals 80/183. -/
theorem cell3_arrivals :
    iter 80 20106514 = 1 ∧ iter 183 180958625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20106514 ↔ P 180958625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20106514 ≠ iter k 180958625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2181: u = 19 + 2181*32 = 69811, B = 40211218, arrivals 111/192. -/
theorem cell4_arrivals :
    iter 111 40211218 = 1 ∧ iter 192 361900961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40211218 ↔ P 361900961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40211218 ≠ iter k 361900961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2181: u = 3 + 2181*64 = 139587, B = 80402194, arrivals 139/139. -/
theorem cell5_arrivals :
    iter 139 80402194 = 1 ∧ iter 139 723619745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80402194 ↔ P 723619745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 5439413. -/
theorem cell5_meet : iter 34 80402194 = iter 34 723619745 := by
  decide +kernel
/-- Cell 6 at j = 2181: u = 99 + 2181*128 = 279267, B = 160857874, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 160857874 = 1 ∧ iter 159 1447720865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160857874 ↔ P 1447720865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 18179. -/
theorem cell6_meet : iter 67 160857874 = iter 67 1447720865 := by
  decide +kernel
/-- Cell 7 at j = 2181: u = 35 + 2181*256 = 558371, B = 321621778, arrivals 168/141. -/
theorem cell7_arrivals :
    iter 168 321621778 = 1 ∧ iter 141 2894596001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321621778 ↔ P 2894596001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 321621778 ≠ iter k 2894596001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2181: u = 419 + 2181*512 = 1117091, B = 643444498, arrivals 161/134. -/
theorem cell8_arrivals :
    iter 161 643444498 = 1 ∧ iter 134 5791000481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643444498 ↔ P 5791000481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 643444498 ≠ iter k 5791000481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2181: u = 675 + 2181*1024 = 2234019, B = 1286795026, arrivals 86/227. -/
theorem cell9_arrivals :
    iter 86 1286795026 = 1 ∧ iter 227 11581155233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1286795026 ↔ P 11581155233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1286795026 ≠ iter k 11581155233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2181: u = 163 + 2181*2048 = 4466851, B = 2572906258, arrivals 190/171. -/
theorem cell10_arrivals :
    iter 190 2572906258 = 1 ∧ iter 171 23156156321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2572906258 ↔ P 23156156321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2572906258 ≠ iter k 23156156321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2181: u = 1187 + 2181*4096 = 8934563, B = 5146308370, arrivals 164/126. -/
theorem cell11_arrivals :
    iter 164 5146308370 = 1 ∧ iter 126 46316775329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5146308370 ↔ P 46316775329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 5146308370 = iter 163 46316775329 := by
  decide +kernel
/-- Cell 12 at j = 2181: u = 7331 + 2181*8192 = 17874083, B = 10295471890, arrivals 89/230. -/
theorem cell12_arrivals :
    iter 89 10295471890 = 1 ∧ iter 230 92659247009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10295471890 ↔ P 92659247009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10295471890 ≠ iter k 92659247009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2181: u = 3235 + 2181*16384 = 35736739, B = 20584361746, arrivals 120/120. -/
theorem cell13_arrivals :
    iter 120 20584361746 = 1 ∧ iter 120 185259255713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20584361746 ↔ P 185259255713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 193853. -/
theorem cell13_meet : iter 69 20584361746 = iter 69 185259255713 := by
  decide +kernel
/-- Cell 14 at j = 2181: u = 11427 + 2181*32768 = 71478435, B = 41171578642, arrivals 194/140. -/
theorem cell14_arrivals :
    iter 194 41171578642 = 1 ∧ iter 140 370544207777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41171578642 ↔ P 370544207777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 41171578642 = iter 193 370544207777 := by
  decide +kernel
/-- Cell 16 at j = 2181: u = 27811 + 2181*131072 = 285895843, B = 164676005650, arrivals 93/120. -/
theorem cell16_arrivals :
    iter 93 164676005650 = 1 ∧ iter 120 1482084050849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164676005650 ↔ P 1482084050849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 164676005650 ≠ iter k 1482084050849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2181: u = 224419 + 2181*262144 = 571960483, B = 329449238290, arrivals 151/140. -/
theorem cell17_arrivals :
    iter 151 329449238290 = 1 ∧ iter 140 2965043144609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329449238290 ↔ P 2965043144609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 329449238290 ≠ iter k 2965043144609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2181: u = 93347 + 2181*524288 = 1143565475, B = 658693713682, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 658693713682 = 1 ∧ iter 179 5928243423137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658693713682 ↔ P 5928243423137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 3503. -/
theorem cell18_meet : iter 121 658693713682 = iter 121 5928243423137 := by
  decide +kernel
/-- Cell 28 at j = 2181: u = 409824419 + 2181*452984832 = 988369743011, B = 569300971974418, arrivals 241/263. -/
theorem cell28_arrivals :
    iter 241 569300971974418 = 1 ∧ iter 263 5123708747769761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569300971974418 ↔ P 5123708747769761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 262, value 2. -/
theorem cell28_meet : iter 262 569300971974418 = iter 262 5123708747769761 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 2181: [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2512594 ≠ iter k 22613345 ∧
    iter k 5025682 ≠ iter k 45231137 ∧
    iter k 10054162 ≠ iter k 90487457 ∧
    iter k 20106514 ≠ iter k 180958625 ∧
    iter k 40211218 ≠ iter k 361900961 ∧
    iter k 321621778 ≠ iter k 2894596001 ∧
    iter k 643444498 ≠ iter k 5791000481 ∧
    iter k 1286795026 ≠ iter k 11581155233 ∧
    iter k 2572906258 ≠ iter k 23156156321 ∧
    iter k 10295471890 ≠ iter k 92659247009 ∧
    iter k 164676005650 ≠ iter k 1482084050849 ∧
    iter k 329449238290 ≠ iter k 2965043144609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2181
