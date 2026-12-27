set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 650.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 650, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 650 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 650.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ650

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










/-- Cell 0 at j = 650: u = 0 + 650*2 = 1300, B = 748882, arrivals 61/75. -/
theorem cell0_arrivals :
    iter 61 748882 = 1 ∧ iter 75 6739937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748882 ↔ P 6739937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 748882 = iter 74 6739937 := by
  decide +kernel
/-- Cell 1 at j = 650: u = 1 + 650*4 = 2601, B = 1498258, arrivals 76/138. -/
theorem cell1_arrivals :
    iter 76 1498258 = 1 ∧ iter 138 13484321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1498258 ↔ P 13484321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 1498258 = iter 137 13484321 := by
  decide +kernel
/-- Cell 2 at j = 650: u = 7 + 650*8 = 5207, B = 2999314, arrivals 166/166. -/
theorem cell2_arrivals :
    iter 166 2999314 = 1 ∧ iter 166 26993825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2999314 ↔ P 26993825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 47. -/
theorem cell2_meet : iter 100 2999314 = iter 100 26993825 := by
  decide +kernel
/-- Cell 3 at j = 650: u = 11 + 650*16 = 10411, B = 5996818, arrivals 94/167. -/
theorem cell3_arrivals :
    iter 94 5996818 = 1 ∧ iter 167 53971361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5996818 ↔ P 53971361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5996818 ≠ iter k 53971361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 650: u = 19 + 650*32 = 20819, B = 11991826, arrivals 122/79. -/
theorem cell4_arrivals :
    iter 122 11991826 = 1 ∧ iter 79 107926433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11991826 ↔ P 107926433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11991826 ≠ iter k 107926433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 650: u = 3 + 650*64 = 41603, B = 23963410, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 23963410 = 1 ∧ iter 85 215670689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23963410 ↔ P 215670689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 512954. -/
theorem cell5_meet : iter 42 23963410 = iter 42 215670689 := by
  decide +kernel
/-- Cell 6 at j = 650: u = 99 + 650*128 = 83299, B = 47980306, arrivals 113/143. -/
theorem cell6_arrivals :
    iter 113 47980306 = 1 ∧ iter 143 431822753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47980306 ↔ P 431822753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 47980306 = iter 142 431822753 := by
  decide +kernel
/-- Cell 7 at j = 650: u = 35 + 650*256 = 166435, B = 95866642, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 95866642 = 1 ∧ iter 166 862799777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95866642 ↔ P 862799777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 2024471. -/
theorem cell7_meet : iter 23 95866642 = iter 23 862799777 := by
  decide +kernel
/-- Cell 8 at j = 650: u = 419 + 650*512 = 333219, B = 191934226, arrivals 348/83. -/
theorem cell8_arrivals :
    iter 348 191934226 = 1 ∧ iter 83 1727408033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191934226 ↔ P 1727408033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 191934226 ≠ iter k 1727408033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 650: u = 675 + 650*1024 = 666275, B = 383774482, arrivals 200/154. -/
theorem cell9_arrivals :
    iter 200 383774482 = 1 ∧ iter 154 3453970337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383774482 ↔ P 3453970337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 383774482 = iter 199 3453970337 := by
  decide +kernel
/-- Cell 10 at j = 650: u = 163 + 650*2048 = 1331363, B = 766865170, arrivals 117/166. -/
theorem cell10_arrivals :
    iter 117 766865170 = 1 ∧ iter 166 6901786529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766865170 ↔ P 6901786529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 766865170 ≠ iter k 6901786529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 650: u = 1187 + 650*4096 = 2663587, B = 1534226194, arrivals 118/159. -/
theorem cell11_arrivals :
    iter 118 1534226194 = 1 ∧ iter 159 13808035745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1534226194 ↔ P 13808035745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1534226194 ≠ iter k 13808035745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 650: u = 7331 + 650*8192 = 5332131, B = 3071307538, arrivals 195/195. -/
theorem cell12_arrivals :
    iter 195 3071307538 = 1 ∧ iter 195 27641767841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3071307538 ↔ P 27641767841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 10400825. -/
theorem cell12_meet : iter 51 3071307538 = iter 51 27641767841 := by
  decide +kernel
/-- Cell 13 at j = 650: u = 3235 + 650*16384 = 10652835, B = 6136033042, arrivals 88/261. -/
theorem cell13_arrivals :
    iter 88 6136033042 = 1 ∧ iter 261 55224297377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6136033042 ↔ P 55224297377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6136033042 ≠ iter k 55224297377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 650: u = 11427 + 650*32768 = 21310627, B = 12274921234, arrivals 113/173. -/
theorem cell14_arrivals :
    iter 113 12274921234 = 1 ∧ iter 173 110474291105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12274921234 ↔ P 110474291105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 12274921234 = iter 172 110474291105 := by
  decide +kernel
/-- Cell 16 at j = 650: u = 27811 + 650*131072 = 85224611, B = 49089376018, arrivals 164/91. -/
theorem cell16_arrivals :
    iter 164 49089376018 = 1 ∧ iter 91 441804384161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49089376018 ↔ P 441804384161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49089376018 ≠ iter k 441804384161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 650: u = 224419 + 650*262144 = 170618019, B = 98275979026, arrivals 124/208. -/
theorem cell17_arrivals :
    iter 124 98275979026 = 1 ∧ iter 208 884483811233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98275979026 ↔ P 884483811233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 98275979026 = iter 207 884483811233 := by
  decide +kernel
/-- Cell 18 at j = 650: u = 93347 + 650*524288 = 340880547, B = 196347195154, arrivals 136/166. -/
theorem cell18_arrivals :
    iter 136 196347195154 = 1 ∧ iter 166 1767124756385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196347195154 ↔ P 1767124756385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 196347195154 = iter 165 1767124756385 := by
  decide +kernel
/-- Cell 28 at j = 650: u = 409824419 + 650*452984832 = 294849965219, B = 169833579966226, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 169833579966226 = 1 ∧ iter 214 1528502219696033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169833579966226 ↔ P 1528502219696033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 8986440206. -/
theorem cell28_meet : iter 57 169833579966226 = iter 57 1528502219696033 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 650: [3, 4, 8, 10, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5996818 ≠ iter k 53971361 ∧
    iter k 11991826 ≠ iter k 107926433 ∧
    iter k 191934226 ≠ iter k 1727408033 ∧
    iter k 766865170 ≠ iter k 6901786529 ∧
    iter k 1534226194 ≠ iter k 13808035745 ∧
    iter k 6136033042 ≠ iter k 55224297377 ∧
    iter k 49089376018 ≠ iter k 441804384161 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ650
