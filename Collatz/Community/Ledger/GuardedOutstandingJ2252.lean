set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2252.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2252, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2252 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2252.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2252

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










/-- Cell 0 at j = 2252: u = 0 + 2252*2 = 4504, B = 2594386, arrivals 123/207. -/
theorem cell0_arrivals :
    iter 123 2594386 = 1 ∧ iter 207 23349473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2594386 ↔ P 23349473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 206, value 2. -/
theorem cell0_meet : iter 206 2594386 = iter 206 23349473 := by
  decide +kernel
/-- Cell 1 at j = 2252: u = 1 + 2252*4 = 9009, B = 5189266, arrivals 124/119. -/
theorem cell1_arrivals :
    iter 124 5189266 = 1 ∧ iter 119 46703393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5189266 ↔ P 46703393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5189266 ≠ iter k 46703393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2252: u = 7 + 2252*8 = 18023, B = 10381330, arrivals 125/144. -/
theorem cell2_arrivals :
    iter 125 10381330 = 1 ∧ iter 144 93431969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10381330 ↔ P 93431969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10381330 ≠ iter k 93431969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2252: u = 11 + 2252*16 = 36043, B = 20760850, arrivals 121/210. -/
theorem cell3_arrivals :
    iter 121 20760850 = 1 ∧ iter 210 186847649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20760850 ↔ P 186847649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20760850 ≠ iter k 186847649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2252: u = 19 + 2252*32 = 72083, B = 41519890, arrivals 70/70. -/
theorem cell4_arrivals :
    iter 70 41519890 = 1 ∧ iter 70 373679009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41519890 ↔ P 373679009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 1169066. -/
theorem cell4_meet : iter 21 41519890 = iter 21 373679009 := by
  decide +kernel
/-- Cell 5 at j = 2252: u = 3 + 2252*64 = 144131, B = 83019538, arrivals 166/128. -/
theorem cell5_arrivals :
    iter 166 83019538 = 1 ∧ iter 128 747175841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83019538 ↔ P 747175841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 83019538 = iter 165 747175841 := by
  decide +kernel
/-- Cell 6 at j = 2252: u = 99 + 2252*128 = 288355, B = 166092562, arrivals 129/83. -/
theorem cell6_arrivals :
    iter 129 166092562 = 1 ∧ iter 83 1494833057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166092562 ↔ P 1494833057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 166092562 = iter 128 1494833057 := by
  decide +kernel
/-- Cell 7 at j = 2252: u = 35 + 2252*256 = 576547, B = 332091154, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 332091154 = 1 ∧ iter 149 2988820385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332091154 ↔ P 2988820385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33246614. -/
theorem cell7_meet : iter 16 332091154 = iter 16 2988820385 := by
  decide +kernel
/-- Cell 8 at j = 2252: u = 419 + 2252*512 = 1153443, B = 664383250, arrivals 123/85. -/
theorem cell8_arrivals :
    iter 123 664383250 = 1 ∧ iter 85 5979449249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664383250 ↔ P 5979449249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 664383250 = iter 122 5979449249 := by
  decide +kernel
/-- Cell 9 at j = 2252: u = 675 + 2252*1024 = 2306723, B = 1328672530, arrivals 127/216. -/
theorem cell9_arrivals :
    iter 127 1328672530 = 1 ∧ iter 216 11958052769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1328672530 ↔ P 11958052769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1328672530 ≠ iter k 11958052769 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2252: u = 163 + 2252*2048 = 4612259, B = 2656661266, arrivals 144/128. -/
theorem cell10_arrivals :
    iter 144 2656661266 = 1 ∧ iter 128 23909951393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2656661266 ↔ P 23909951393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2656661266 = iter 143 23909951393 := by
  decide +kernel
/-- Cell 11 at j = 2252: u = 1187 + 2252*4096 = 9225379, B = 5313818386, arrivals 134/199. -/
theorem cell11_arrivals :
    iter 134 5313818386 = 1 ∧ iter 199 47824365473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5313818386 ↔ P 47824365473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5313818386 ≠ iter k 47824365473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2252: u = 7331 + 2252*8192 = 18455715, B = 10630491922, arrivals 154/130. -/
theorem cell12_arrivals :
    iter 154 10630491922 = 1 ∧ iter 130 95674427297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10630491922 ↔ P 95674427297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10630491922 = iter 153 95674427297 := by
  decide +kernel
/-- Cell 13 at j = 2252: u = 3235 + 2252*16384 = 36900003, B = 21254401810, arrivals 131/201. -/
theorem cell13_arrivals :
    iter 131 21254401810 = 1 ∧ iter 201 191289616289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21254401810 ↔ P 191289616289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21254401810 = iter 200 191289616289 := by
  decide +kernel
/-- Cell 14 at j = 2252: u = 11427 + 2252*32768 = 73804963, B = 42511658770, arrivals 202/221. -/
theorem cell14_arrivals :
    iter 202 42511658770 = 1 ∧ iter 221 382604928929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42511658770 ↔ P 382604928929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42511658770 ≠ iter k 382604928929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2252: u = 27811 + 2252*131072 = 295201955, B = 170036326162, arrivals 134/134. -/
theorem cell16_arrivals :
    iter 134 170036326162 = 1 ∧ iter 134 1530326935457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170036326162 ↔ P 1530326935457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 1351100. -/
theorem cell16_meet : iter 74 170036326162 = iter 74 1530326935457 := by
  decide +kernel
/-- Cell 17 at j = 2252: u = 224419 + 2252*262144 = 590572707, B = 340169879314, arrivals 94/224. -/
theorem cell17_arrivals :
    iter 94 340169879314 = 1 ∧ iter 224 3061528913825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340169879314 ↔ P 3061528913825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 340169879314 = iter 223 3061528913825 := by
  decide +kernel
/-- Cell 18 at j = 2252: u = 93347 + 2252*524288 = 1180789923, B = 680134995730, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 680134995730 = 1 ∧ iter 187 6121214961569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680134995730 ↔ P 6121214961569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 74. -/
theorem cell18_meet : iter 171 680134995730 = iter 171 6121214961569 := by
  decide +kernel
/-- Cell 28 at j = 2252: u = 409824419 + 2252*452984832 = 1020531666083, B = 587826239663890, arrivals 141/141. -/
theorem cell28_arrivals :
    iter 141 587826239663890 = 1 ∧ iter 141 5290436156975009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587826239663890 ↔ P 5290436156975009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 4607966576. -/
theorem cell28_meet : iter 55 587826239663890 = iter 55 5290436156975009 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2252: [1, 2, 3, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5189266 ≠ iter k 46703393 ∧
    iter k 10381330 ≠ iter k 93431969 ∧
    iter k 20760850 ≠ iter k 186847649 ∧
    iter k 1328672530 ≠ iter k 11958052769 ∧
    iter k 5313818386 ≠ iter k 47824365473 ∧
    iter k 42511658770 ≠ iter k 382604928929 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2252
