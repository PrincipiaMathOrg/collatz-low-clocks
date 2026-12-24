set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1976.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1976, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1976 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1976.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1976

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










/-- Cell 0 at j = 1976: u = 0 + 1976*2 = 3952, B = 2276434, arrivals 80/156. -/
theorem cell0_arrivals :
    iter 80 2276434 = 1 ∧ iter 156 20487905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2276434 ↔ P 20487905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 2276434 = iter 155 20487905 := by
  decide +kernel
/-- Cell 1 at j = 1976: u = 1 + 1976*4 = 7905, B = 4553362, arrivals 89/57. -/
theorem cell1_arrivals :
    iter 89 4553362 = 1 ∧ iter 57 40980257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4553362 ↔ P 40980257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 4553362 = iter 88 40980257 := by
  decide +kernel
/-- Cell 2 at j = 1976: u = 7 + 1976*8 = 15815, B = 9109522, arrivals 58/139. -/
theorem cell2_arrivals :
    iter 58 9109522 = 1 ∧ iter 139 81985697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9109522 ↔ P 81985697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9109522 ≠ iter k 81985697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1976: u = 11 + 1976*16 = 31627, B = 18217234, arrivals 75/132. -/
theorem cell3_arrivals :
    iter 75 18217234 = 1 ∧ iter 132 163955105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18217234 ↔ P 163955105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18217234 ≠ iter k 163955105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1976: u = 19 + 1976*32 = 63251, B = 36432658, arrivals 92/76. -/
theorem cell4_arrivals :
    iter 92 36432658 = 1 ∧ iter 76 327893921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36432658 ↔ P 327893921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 36432658 = iter 91 327893921 := by
  decide +kernel
/-- Cell 5 at j = 1976: u = 3 + 1976*64 = 126467, B = 72845074, arrivals 161/234. -/
theorem cell5_arrivals :
    iter 161 72845074 = 1 ∧ iter 234 655605665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72845074 ↔ P 655605665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72845074 ≠ iter k 655605665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1976: u = 99 + 1976*128 = 253027, B = 145743634, arrivals 162/143. -/
theorem cell6_arrivals :
    iter 162 145743634 = 1 ∧ iter 143 1311692705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145743634 ↔ P 1311692705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 145743634 ≠ iter k 1311692705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1976: u = 35 + 1976*256 = 505891, B = 291393298, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 291393298 = 1 ∧ iter 87 2622539681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291393298 ↔ P 2622539681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29172233. -/
theorem cell7_meet : iter 16 291393298 = iter 16 2622539681 := by
  decide +kernel
/-- Cell 8 at j = 1976: u = 419 + 1976*512 = 1012131, B = 582987538, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 582987538 = 1 ∧ iter 180 5246887841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582987538 ↔ P 5246887841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 43773437. -/
theorem cell8_meet : iter 18 582987538 = iter 18 5246887841 := by
  decide +kernel
/-- Cell 9 at j = 1976: u = 675 + 1976*1024 = 2024099, B = 1165881106, arrivals 116/165. -/
theorem cell9_arrivals :
    iter 116 1165881106 = 1 ∧ iter 165 10492929953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165881106 ↔ P 10492929953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1165881106 ≠ iter k 10492929953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1976: u = 163 + 1976*2048 = 4047011, B = 2331078418, arrivals 155/147. -/
theorem cell10_arrivals :
    iter 155 2331078418 = 1 ∧ iter 147 20979705761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2331078418 ↔ P 20979705761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2331078418 = iter 154 20979705761 := by
  decide +kernel
/-- Cell 11 at j = 1976: u = 1187 + 1976*4096 = 8094883, B = 4662652690, arrivals 83/110. -/
theorem cell11_arrivals :
    iter 83 4662652690 = 1 ∧ iter 110 41963874209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4662652690 ↔ P 41963874209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4662652690 ≠ iter k 41963874209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1976: u = 7331 + 1976*8192 = 16194723, B = 9328160530, arrivals 100/111. -/
theorem cell12_arrivals :
    iter 100 9328160530 = 1 ∧ iter 111 83953444769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9328160530 ↔ P 83953444769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9328160530 ≠ iter k 83953444769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1976: u = 3235 + 1976*16384 = 32378019, B = 18649739026, arrivals 158/139. -/
theorem cell13_arrivals :
    iter 158 18649739026 = 1 ∧ iter 139 167847651233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18649739026 ↔ P 167847651233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18649739026 ≠ iter k 167847651233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1976: u = 11427 + 1976*32768 = 64760995, B = 37302333202, arrivals 102/197. -/
theorem cell14_arrivals :
    iter 102 37302333202 = 1 ∧ iter 197 335720998817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37302333202 ↔ P 335720998817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37302333202 ≠ iter k 335720998817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1976: u = 27811 + 1976*131072 = 259026083, B = 149199023890, arrivals 172/161. -/
theorem cell16_arrivals :
    iter 172 149199023890 = 1 ∧ iter 161 1342791215009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149199023890 ↔ P 1342791215009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 149199023890 ≠ iter k 1342791215009 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1976: u = 224419 + 1976*262144 = 518220963, B = 298495274770, arrivals 173/108. -/
theorem cell17_arrivals :
    iter 173 298495274770 = 1 ∧ iter 108 2686457472929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298495274770 ↔ P 2686457472929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 298495274770 ≠ iter k 2686457472929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1976: u = 93347 + 1976*524288 = 1036086435, B = 596785786642, arrivals 163/158. -/
theorem cell18_arrivals :
    iter 163 596785786642 = 1 ∧ iter 158 5371072079777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596785786642 ↔ P 5371072079777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 596785786642 ≠ iter k 5371072079777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1976: u = 409824419 + 1976*452984832 = 895507852451, B = 515812523011858, arrivals 149/233. -/
theorem cell28_arrivals :
    iter 149 515812523011858 = 1 ∧ iter 233 4642312707106721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515812523011858 ↔ P 4642312707106721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 515812523011858 = iter 232 4642312707106721 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 1976: [2, 3, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9109522 ≠ iter k 81985697 ∧
    iter k 18217234 ≠ iter k 163955105 ∧
    iter k 72845074 ≠ iter k 655605665 ∧
    iter k 145743634 ≠ iter k 1311692705 ∧
    iter k 1165881106 ≠ iter k 10492929953 ∧
    iter k 4662652690 ≠ iter k 41963874209 ∧
    iter k 9328160530 ≠ iter k 83953444769 ∧
    iter k 18649739026 ≠ iter k 167847651233 ∧
    iter k 37302333202 ≠ iter k 335720998817 ∧
    iter k 149199023890 ≠ iter k 1342791215009 ∧
    iter k 298495274770 ≠ iter k 2686457472929 ∧
    iter k 596785786642 ≠ iter k 5371072079777 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1976
