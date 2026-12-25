set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2379.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2379, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2379 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2379.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2379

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










/-- Cell 0 at j = 2379: u = 0 + 2379*2 = 4758, B = 2740690, arrivals 131/215. -/
theorem cell0_arrivals :
    iter 131 2740690 = 1 ∧ iter 215 24666209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2740690 ↔ P 24666209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 214, value 2. -/
theorem cell0_meet : iter 214 2740690 = iter 214 24666209 := by
  decide +kernel
/-- Cell 1 at j = 2379: u = 1 + 2379*4 = 9517, B = 5481874, arrivals 105/127. -/
theorem cell1_arrivals :
    iter 105 5481874 = 1 ∧ iter 127 49336865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5481874 ↔ P 49336865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 5481874 = iter 126 49336865 := by
  decide +kernel
/-- Cell 2 at j = 2379: u = 7 + 2379*8 = 19039, B = 10966546, arrivals 160/160. -/
theorem cell2_arrivals :
    iter 160 10966546 = 1 ∧ iter 160 98698913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10966546 ↔ P 98698913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 123653. -/
theorem cell2_meet : iter 35 10966546 = iter 35 98698913 := by
  decide +kernel
/-- Cell 3 at j = 2379: u = 11 + 2379*16 = 38075, B = 21931282, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 21931282 = 1 ∧ iter 99 197381537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21931282 ↔ P 197381537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 497. -/
theorem cell3_meet : iter 82 21931282 = iter 82 197381537 := by
  decide +kernel
/-- Cell 4 at j = 2379: u = 19 + 2379*32 = 76147, B = 43860754, arrivals 116/130. -/
theorem cell4_arrivals :
    iter 116 43860754 = 1 ∧ iter 130 394746785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43860754 ↔ P 394746785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 43860754 = iter 129 394746785 := by
  decide +kernel
/-- Cell 5 at j = 2379: u = 3 + 2379*64 = 152259, B = 87701266, arrivals 82/117. -/
theorem cell5_arrivals :
    iter 82 87701266 = 1 ∧ iter 117 789311393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87701266 ↔ P 789311393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87701266 ≠ iter k 789311393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2379: u = 99 + 2379*128 = 304611, B = 175456018, arrivals 229/102. -/
theorem cell6_arrivals :
    iter 229 175456018 = 1 ∧ iter 102 1579104161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175456018 ↔ P 1579104161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 175456018 ≠ iter k 1579104161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2379: u = 35 + 2379*256 = 609059, B = 350818066, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 350818066 = 1 ∧ iter 176 3157362593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350818066 ↔ P 3157362593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 50177. -/
theorem cell7_meet : iter 73 350818066 = iter 73 3157362593 := by
  decide +kernel
/-- Cell 8 at j = 2379: u = 419 + 2379*512 = 1218467, B = 701837074, arrivals 82/104. -/
theorem cell8_arrivals :
    iter 82 701837074 = 1 ∧ iter 104 6316533665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701837074 ↔ P 6316533665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 103, value 2. -/
theorem cell8_meet : iter 103 701837074 = iter 103 6316533665 := by
  decide +kernel
/-- Cell 9 at j = 2379: u = 675 + 2379*1024 = 2436771, B = 1403580178, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1403580178 = 1 ∧ iter 105 12632221601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1403580178 ↔ P 12632221601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 5557538. -/
theorem cell9_meet : iter 27 1403580178 = iter 27 12632221601 := by
  decide +kernel
/-- Cell 10 at j = 2379: u = 163 + 2379*2048 = 4872355, B = 2806476562, arrivals 133/136. -/
theorem cell10_arrivals :
    iter 133 2806476562 = 1 ∧ iter 136 25258289057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2806476562 ↔ P 25258289057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2806476562 ≠ iter k 25258289057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2379: u = 1187 + 2379*4096 = 9745571, B = 5613448978, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 5613448978 = 1 ∧ iter 137 50521040801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5613448978 ↔ P 50521040801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 26702156. -/
theorem cell11_meet : iter 41 5613448978 = iter 41 50521040801 := by
  decide +kernel
/-- Cell 12 at j = 2379: u = 7331 + 2379*8192 = 19496099, B = 11229753106, arrivals 170/170. -/
theorem cell12_arrivals :
    iter 170 11229753106 = 1 ∧ iter 170 101067777953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11229753106 ↔ P 101067777953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 173. -/
theorem cell12_meet : iter 148 11229753106 = iter 148 101067777953 := by
  decide +kernel
/-- Cell 13 at j = 2379: u = 3235 + 2379*16384 = 38980771, B = 22452924178, arrivals 266/139. -/
theorem cell13_arrivals :
    iter 266 22452924178 = 1 ∧ iter 139 202076317601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22452924178 ↔ P 202076317601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22452924178 ≠ iter k 202076317601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2379: u = 11427 + 2379*32768 = 77966499, B = 44908703506, arrivals 91/294. -/
theorem cell14_arrivals :
    iter 91 44908703506 = 1 ∧ iter 294 404178331553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44908703506 ↔ P 404178331553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44908703506 ≠ iter k 404178331553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2379: u = 27811 + 2379*131072 = 311848099, B = 179624505106, arrivals 204/93. -/
theorem cell16_arrivals :
    iter 204 179624505106 = 1 ∧ iter 93 1616620545953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179624505106 ↔ P 1616620545953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 179624505106 ≠ iter k 1616620545953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2379: u = 224419 + 2379*262144 = 623864995, B = 359346237202, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 359346237202 = 1 ∧ iter 159 3234116134817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359346237202 ↔ P 3234116134817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 3212264. -/
theorem cell17_meet : iter 77 359346237202 = iter 77 3234116134817 := by
  decide +kernel
/-- Cell 18 at j = 2379: u = 93347 + 2379*524288 = 1247374499, B = 718487711506, arrivals 144/160. -/
theorem cell18_arrivals :
    iter 144 718487711506 = 1 ∧ iter 160 6466389403553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718487711506 ↔ P 6466389403553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 718487711506 = iter 159 6466389403553 := by
  decide +kernel
/-- Cell 28 at j = 2379: u = 409824419 + 2379*452984832 = 1078060739747, B = 620962986094354, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 620962986094354 = 1 ∧ iter 249 5588666874849185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620962986094354 ↔ P 5588666874849185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 25961201831. -/
theorem cell28_meet : iter 51 620962986094354 = iter 51 5588666874849185 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2379: [5, 6, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 87701266 ≠ iter k 789311393 ∧
    iter k 175456018 ≠ iter k 1579104161 ∧
    iter k 2806476562 ≠ iter k 25258289057 ∧
    iter k 22452924178 ≠ iter k 202076317601 ∧
    iter k 44908703506 ≠ iter k 404178331553 ∧
    iter k 179624505106 ≠ iter k 1616620545953 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2379
