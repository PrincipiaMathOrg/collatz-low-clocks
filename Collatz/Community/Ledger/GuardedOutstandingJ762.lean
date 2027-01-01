set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 762.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 762, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 762 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 762.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ762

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










/-- Cell 0 at j = 762: u = 0 + 762*2 = 1524, B = 877906, arrivals 123/115. -/
theorem cell0_arrivals :
    iter 123 877906 = 1 ∧ iter 115 7901153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877906 ↔ P 7901153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 877906 = iter 122 7901153 := by
  decide +kernel
/-- Cell 1 at j = 762: u = 1 + 762*4 = 3049, B = 1756306, arrivals 132/67. -/
theorem cell1_arrivals :
    iter 132 1756306 = 1 ∧ iter 67 15806753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1756306 ↔ P 15806753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1756306 ≠ iter k 15806753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 762: u = 7 + 762*8 = 6103, B = 3515410, arrivals 106/133. -/
theorem cell2_arrivals :
    iter 106 3515410 = 1 ∧ iter 133 31638689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3515410 ↔ P 31638689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3515410 ≠ iter k 31638689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 762: u = 11 + 762*16 = 12203, B = 7029010, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 7029010 = 1 ∧ iter 102 63261089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7029010 ↔ P 63261089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 3017. -/
theorem cell3_meet : iter 73 7029010 = iter 73 63261089 := by
  decide +kernel
/-- Cell 4 at j = 762: u = 19 + 762*32 = 24403, B = 14056210, arrivals 127/89. -/
theorem cell4_arrivals :
    iter 127 14056210 = 1 ∧ iter 89 126505889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14056210 ↔ P 126505889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 14056210 = iter 126 126505889 := by
  decide +kernel
/-- Cell 5 at j = 762: u = 3 + 762*64 = 48771, B = 28092178, arrivals 155/104. -/
theorem cell5_arrivals :
    iter 155 28092178 = 1 ∧ iter 104 252829601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28092178 ↔ P 252829601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28092178 ≠ iter k 252829601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 762: u = 99 + 762*128 = 97635, B = 56237842, arrivals 213/213. -/
theorem cell6_arrivals :
    iter 213 56237842 = 1 ∧ iter 213 506140577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56237842 ↔ P 506140577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 451433. -/
theorem cell6_meet : iter 45 56237842 = iter 45 506140577 := by
  decide +kernel
/-- Cell 7 at j = 762: u = 35 + 762*256 = 195107, B = 112381714, arrivals 122/195. -/
theorem cell7_arrivals :
    iter 122 112381714 = 1 ∧ iter 195 1011435425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112381714 ↔ P 1011435425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 112381714 ≠ iter k 1011435425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 762: u = 419 + 762*512 = 390563, B = 224964370, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 224964370 = 1 ∧ iter 93 2024679329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224964370 ↔ P 2024679329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 85512611. -/
theorem cell8_meet : iter 22 224964370 = iter 22 2024679329 := by
  decide +kernel
/-- Cell 9 at j = 762: u = 675 + 762*1024 = 780963, B = 449834770, arrivals 170/197. -/
theorem cell9_arrivals :
    iter 170 449834770 = 1 ∧ iter 197 4048512929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449834770 ↔ P 4048512929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 449834770 ≠ iter k 4048512929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 762: u = 163 + 762*2048 = 1560739, B = 898985746, arrivals 160/198. -/
theorem cell10_arrivals :
    iter 160 898985746 = 1 ∧ iter 198 8090871713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898985746 ↔ P 8090871713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 898985746 = iter 197 8090871713 := by
  decide +kernel
/-- Cell 11 at j = 762: u = 1187 + 762*4096 = 3122339, B = 1798467346, arrivals 164/134. -/
theorem cell11_arrivals :
    iter 164 1798467346 = 1 ∧ iter 134 16186206113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1798467346 ↔ P 16186206113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 1798467346 = iter 163 16186206113 := by
  decide +kernel
/-- Cell 12 at j = 762: u = 7331 + 762*8192 = 6249635, B = 3599789842, arrivals 127/143. -/
theorem cell12_arrivals :
    iter 127 3599789842 = 1 ∧ iter 143 32398108577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3599789842 ↔ P 32398108577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 3599789842 = iter 142 32398108577 := by
  decide +kernel
/-- Cell 13 at j = 762: u = 3235 + 762*16384 = 12487843, B = 7192997650, arrivals 98/144. -/
theorem cell13_arrivals :
    iter 98 7192997650 = 1 ∧ iter 144 64736978849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7192997650 ↔ P 64736978849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 7192997650 = iter 143 64736978849 := by
  decide +kernel
/-- Cell 14 at j = 762: u = 11427 + 762*32768 = 24980643, B = 14388850450, arrivals 129/240. -/
theorem cell14_arrivals :
    iter 129 14388850450 = 1 ∧ iter 240 129499654049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14388850450 ↔ P 129499654049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14388850450 ≠ iter k 129499654049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 762: u = 27811 + 762*131072 = 99904675, B = 57545092882, arrivals 158/204. -/
theorem cell16_arrivals :
    iter 158 57545092882 = 1 ∧ iter 204 517905835937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57545092882 ↔ P 517905835937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 57545092882 = iter 203 517905835937 := by
  decide +kernel
/-- Cell 17 at j = 762: u = 224419 + 762*262144 = 199978147, B = 115187412754, arrivals 148/213. -/
theorem cell17_arrivals :
    iter 148 115187412754 = 1 ∧ iter 213 1036686714785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115187412754 ↔ P 1036686714785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 115187412754 ≠ iter k 1036686714785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 762: u = 93347 + 762*524288 = 399600803, B = 230170062610, arrivals 160/244. -/
theorem cell18_arrivals :
    iter 160 230170062610 = 1 ∧ iter 244 2071530563489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230170062610 ↔ P 2071530563489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 230170062610 = iter 243 2071530563489 := by
  decide +kernel
/-- Cell 28 at j = 762: u = 409824419 + 762*452984832 = 345584266403, B = 199056537448210, arrivals 154/295. -/
theorem cell28_arrivals :
    iter 154 199056537448210 = 1 ∧ iter 295 1791508837033889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199056537448210 ↔ P 1791508837033889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 199056537448210 ≠ iter k 1791508837033889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 762: [1, 2, 5, 7, 9, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1756306 ≠ iter k 15806753 ∧
    iter k 3515410 ≠ iter k 31638689 ∧
    iter k 28092178 ≠ iter k 252829601 ∧
    iter k 112381714 ≠ iter k 1011435425 ∧
    iter k 449834770 ≠ iter k 4048512929 ∧
    iter k 14388850450 ≠ iter k 129499654049 ∧
    iter k 115187412754 ≠ iter k 1036686714785 ∧
    iter k 199056537448210 ≠ iter k 1791508837033889 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ762
