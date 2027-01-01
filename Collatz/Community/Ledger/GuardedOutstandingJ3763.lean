set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3763.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3763, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3763 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3763.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3763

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










/-- Cell 0 at j = 3763: u = 0 + 3763*2 = 7526, B = 4335058, arrivals 176/81. -/
theorem cell0_arrivals :
    iter 176 4335058 = 1 ∧ iter 81 39015521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4335058 ↔ P 39015521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4335058 ≠ iter k 39015521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3763: u = 1 + 3763*4 = 15053, B = 8670610, arrivals 82/101. -/
theorem cell1_arrivals :
    iter 82 8670610 = 1 ∧ iter 101 78035489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8670610 ↔ P 78035489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8670610 ≠ iter k 78035489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3763: u = 7 + 3763*8 = 30111, B = 17344018, arrivals 102/159. -/
theorem cell2_arrivals :
    iter 102 17344018 = 1 ∧ iter 159 156096161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17344018 ↔ P 156096161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17344018 ≠ iter k 156096161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3763: u = 11 + 3763*16 = 60219, B = 34686226, arrivals 103/87. -/
theorem cell3_arrivals :
    iter 103 34686226 = 1 ∧ iter 87 312176033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34686226 ↔ P 312176033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 34686226 = iter 102 312176033 := by
  decide +kernel
/-- Cell 4 at j = 3763: u = 19 + 3763*32 = 120435, B = 69370642, arrivals 150/123. -/
theorem cell4_arrivals :
    iter 150 69370642 = 1 ∧ iter 123 624335777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69370642 ↔ P 624335777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69370642 ≠ iter k 624335777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3763: u = 3 + 3763*64 = 240835, B = 138721042, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 138721042 = 1 ∧ iter 108 1248489377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138721042 ↔ P 1248489377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 2085518. -/
theorem cell5_meet : iter 33 138721042 = iter 33 1248489377 := by
  decide +kernel
/-- Cell 6 at j = 3763: u = 99 + 3763*128 = 481763, B = 277495570, arrivals 155/79. -/
theorem cell6_arrivals :
    iter 155 277495570 = 1 ∧ iter 79 2497460129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277495570 ↔ P 2497460129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 277495570 = iter 154 2497460129 := by
  decide +kernel
/-- Cell 7 at j = 3763: u = 35 + 3763*256 = 963363, B = 554897170, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 554897170 = 1 ∧ iter 164 4994074529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554897170 ↔ P 4994074529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 187489262. -/
theorem cell7_meet : iter 19 554897170 = iter 19 4994074529 := by
  decide +kernel
/-- Cell 8 at j = 3763: u = 419 + 3763*512 = 1927075, B = 1109995282, arrivals 81/154. -/
theorem cell8_arrivals :
    iter 81 1109995282 = 1 ∧ iter 154 9989957537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109995282 ↔ P 9989957537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1109995282 ≠ iter k 9989957537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3763: u = 675 + 3763*1024 = 3853987, B = 2219896594, arrivals 93/109. -/
theorem cell9_arrivals :
    iter 93 2219896594 = 1 ∧ iter 109 19979069345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2219896594 ↔ P 19979069345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 108, value 2. -/
theorem cell9_meet : iter 108 2219896594 = iter 108 19979069345 := by
  decide +kernel
/-- Cell 10 at j = 3763: u = 163 + 3763*2048 = 7706787, B = 4439109394, arrivals 175/113. -/
theorem cell10_arrivals :
    iter 175 4439109394 = 1 ∧ iter 113 39951984545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4439109394 ↔ P 39951984545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4439109394 = iter 174 39951984545 := by
  decide +kernel
/-- Cell 11 at j = 3763: u = 1187 + 3763*4096 = 15414435, B = 8878714642, arrivals 157/176. -/
theorem cell11_arrivals :
    iter 157 8878714642 = 1 ∧ iter 176 79908431777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8878714642 ↔ P 79908431777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8878714642 ≠ iter k 79908431777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3763: u = 7331 + 3763*8192 = 30833827, B = 17760284434, arrivals 131/207. -/
theorem cell12_arrivals :
    iter 131 17760284434 = 1 ∧ iter 207 159842559905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17760284434 ↔ P 159842559905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17760284434 = iter 206 159842559905 := by
  decide +kernel
/-- Cell 13 at j = 3763: u = 3235 + 3763*16384 = 61656227, B = 35513986834, arrivals 178/159. -/
theorem cell13_arrivals :
    iter 178 35513986834 = 1 ∧ iter 159 319625881505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35513986834 ↔ P 319625881505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35513986834 ≠ iter k 319625881505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3763: u = 11427 + 3763*32768 = 123317411, B = 71030828818, arrivals 255/255. -/
theorem cell14_arrivals :
    iter 255 71030828818 = 1 ∧ iter 255 639277459361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71030828818 ↔ P 639277459361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 181019. -/
theorem cell14_meet : iter 101 71030828818 = iter 101 639277459361 := by
  decide +kernel
/-- Cell 16 at j = 3763: u = 27811 + 3763*131072 = 493251747, B = 284113006354, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 284113006354 = 1 ∧ iter 162 2557017057185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284113006354 ↔ P 2557017057185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 21623581415. -/
theorem cell16_meet : iter 37 284113006354 = iter 37 2557017057185 := by
  decide +kernel
/-- Cell 17 at j = 3763: u = 224419 + 3763*262144 = 986672291, B = 568323239698, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 568323239698 = 1 ∧ iter 212 5114909157281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568323239698 ↔ P 5114909157281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 121928348. -/
theorem cell17_meet : iter 74 568323239698 = iter 74 5114909157281 := by
  decide +kernel
/-- Cell 18 at j = 3763: u = 93347 + 3763*524288 = 1972989091, B = 1136441716498, arrivals 156/167. -/
theorem cell18_arrivals :
    iter 156 1136441716498 = 1 ∧ iter 167 10227975448481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136441716498 ↔ P 10227975448481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1136441716498 ≠ iter k 10227975448481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3763: u = 409824419 + 3763*452984832 = 1704991747235, B = 982075246407442, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 982075246407442 = 1 ∧ iter 253 8838677217666977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982075246407442 ↔ P 8838677217666977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 878886686. -/
theorem cell28_meet : iter 93 982075246407442 = iter 93 8838677217666977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3763: [0, 1, 2, 4, 8, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4335058 ≠ iter k 39015521 ∧
    iter k 8670610 ≠ iter k 78035489 ∧
    iter k 17344018 ≠ iter k 156096161 ∧
    iter k 69370642 ≠ iter k 624335777 ∧
    iter k 1109995282 ≠ iter k 9989957537 ∧
    iter k 8878714642 ≠ iter k 79908431777 ∧
    iter k 35513986834 ≠ iter k 319625881505 ∧
    iter k 1136441716498 ≠ iter k 10227975448481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3763
