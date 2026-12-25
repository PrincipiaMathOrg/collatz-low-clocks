set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1233.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1233, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1233 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1233.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1233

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










/-- Cell 0 at j = 1233: u = 0 + 1233*2 = 2466, B = 1420498, arrivals 84/195. -/
theorem cell0_arrivals :
    iter 84 1420498 = 1 ∧ iter 195 12784481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1420498 ↔ P 12784481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1420498 ≠ iter k 12784481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1233: u = 1 + 1233*4 = 4933, B = 2841490, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 2841490 = 1 ∧ iter 85 25573409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2841490 ↔ P 25573409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 136856. -/
theorem cell1_meet : iter 44 2841490 = iter 44 25573409 := by
  decide +kernel
/-- Cell 2 at j = 1233: u = 7 + 1233*8 = 9871, B = 5685778, arrivals 86/151. -/
theorem cell2_arrivals :
    iter 86 5685778 = 1 ∧ iter 151 51172001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5685778 ↔ P 51172001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5685778 ≠ iter k 51172001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1233: u = 11 + 1233*16 = 19739, B = 11369746, arrivals 103/171. -/
theorem cell3_arrivals :
    iter 103 11369746 = 1 ∧ iter 171 102327713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11369746 ↔ P 102327713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 11369746 = iter 170 102327713 := by
  decide +kernel
/-- Cell 4 at j = 1233: u = 19 + 1233*32 = 39475, B = 22737682, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 22737682 = 1 ∧ iter 88 204639137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22737682 ↔ P 204639137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 128189. -/
theorem cell4_meet : iter 36 22737682 = iter 36 204639137 := by
  decide +kernel
/-- Cell 5 at j = 1233: u = 3 + 1233*64 = 78915, B = 45455122, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 45455122 = 1 ∧ iter 154 409096097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45455122 ↔ P 409096097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 99, value 155. -/
theorem cell5_meet : iter 99 45455122 = iter 99 409096097 := by
  decide +kernel
/-- Cell 6 at j = 1233: u = 99 + 1233*128 = 157923, B = 90963730, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 90963730 = 1 ∧ iter 163 818673569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90963730 ↔ P 818673569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 38898893. -/
theorem cell6_meet : iter 25 90963730 = iter 25 818673569 := by
  decide +kernel
/-- Cell 7 at j = 1233: u = 35 + 1233*256 = 315683, B = 181833490, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 181833490 = 1 ∧ iter 91 1636501409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181833490 ↔ P 1636501409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 27305822. -/
theorem cell7_meet : iter 17 181833490 = iter 17 1636501409 := by
  decide +kernel
/-- Cell 8 at j = 1233: u = 419 + 1233*512 = 631715, B = 363867922, arrivals 165/146. -/
theorem cell8_arrivals :
    iter 165 363867922 = 1 ∧ iter 146 3274811297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363867922 ↔ P 3274811297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 363867922 ≠ iter k 3274811297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1233: u = 675 + 1233*1024 = 1263267, B = 727641874, arrivals 177/93. -/
theorem cell9_arrivals :
    iter 177 727641874 = 1 ∧ iter 93 6548776865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727641874 ↔ P 6548776865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 727641874 = iter 176 6548776865 := by
  decide +kernel
/-- Cell 10 at j = 1233: u = 163 + 1233*2048 = 2525347, B = 1454599954, arrivals 102/78. -/
theorem cell10_arrivals :
    iter 102 1454599954 = 1 ∧ iter 78 13091399585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1454599954 ↔ P 13091399585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 2. -/
theorem cell10_meet : iter 101 1454599954 = iter 101 13091399585 := by
  decide +kernel
/-- Cell 11 at j = 1233: u = 1187 + 1233*4096 = 5051555, B = 2909695762, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 2909695762 = 1 ∧ iter 168 26187261857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2909695762 ↔ P 26187261857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 6235436. -/
theorem cell11_meet : iter 58 2909695762 = iter 58 26187261857 := by
  decide +kernel
/-- Cell 12 at j = 1233: u = 7331 + 1233*8192 = 10108067, B = 5822246674, arrivals 96/188. -/
theorem cell12_arrivals :
    iter 96 5822246674 = 1 ∧ iter 188 52400220065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5822246674 ↔ P 52400220065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5822246674 = iter 187 52400220065 := by
  decide +kernel
/-- Cell 13 at j = 1233: u = 3235 + 1233*16384 = 20204707, B = 11637911314, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 11637911314 = 1 ∧ iter 162 104741201825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11637911314 ↔ P 104741201825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 2315. -/
theorem cell13_meet : iter 92 11637911314 = iter 92 104741201825 := by
  decide +kernel
/-- Cell 14 at j = 1233: u = 11427 + 1233*32768 = 40414371, B = 23278677778, arrivals 125/190. -/
theorem cell14_arrivals :
    iter 125 23278677778 = 1 ∧ iter 190 209508100001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23278677778 ↔ P 209508100001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23278677778 ≠ iter k 209508100001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1233: u = 27811 + 1233*131072 = 161639587, B = 93104402194, arrivals 116/165. -/
theorem cell16_arrivals :
    iter 116 93104402194 = 1 ∧ iter 165 837939619745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93104402194 ↔ P 837939619745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 93104402194 ≠ iter k 837939619745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1233: u = 224419 + 1233*262144 = 323447971, B = 186306031378, arrivals 101/117. -/
theorem cell17_arrivals :
    iter 101 186306031378 = 1 ∧ iter 117 1676754282401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186306031378 ↔ P 1676754282401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 2. -/
theorem cell17_meet : iter 116 186306031378 = iter 116 1676754282401 := by
  decide +kernel
/-- Cell 18 at j = 1233: u = 93347 + 1233*524288 = 646540451, B = 372407299858, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 372407299858 = 1 ∧ iter 167 3351665698721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372407299858 ↔ P 3351665698721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 116640245. -/
theorem cell18_meet : iter 37 372407299858 = iter 37 3351665698721 := by
  decide +kernel
/-- Cell 28 at j = 1233: u = 409824419 + 1233*452984832 = 558940122275, B = 321949510430482, arrivals 107/161. -/
theorem cell28_arrivals :
    iter 107 321949510430482 = 1 ∧ iter 161 2897545593874337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321949510430482 ↔ P 2897545593874337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 2. -/
theorem cell28_meet : iter 160 321949510430482 = iter 160 2897545593874337 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1233: [0, 2, 8, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1420498 ≠ iter k 12784481 ∧
    iter k 5685778 ≠ iter k 51172001 ∧
    iter k 363867922 ≠ iter k 3274811297 ∧
    iter k 23278677778 ≠ iter k 209508100001 ∧
    iter k 93104402194 ≠ iter k 837939619745 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell8_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1233
