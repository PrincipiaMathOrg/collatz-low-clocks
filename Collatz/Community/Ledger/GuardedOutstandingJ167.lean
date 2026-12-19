set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 167.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 167, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 167 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 167.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ167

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










/-- Cell 0 at j = 167: u = 0 + 167*2 = 334, B = 192466, arrivals 51/51. -/
theorem cell0_arrivals :
    iter 51 192466 = 1 ∧ iter 51 1732193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192466 ↔ P 1732193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 32516. -/
theorem cell0_meet : iter 20 192466 = iter 20 1732193 := by
  decide +kernel
/-- Cell 1 at j = 167: u = 1 + 167*4 = 669, B = 385426, arrivals 41/98. -/
theorem cell1_arrivals :
    iter 41 385426 = 1 ∧ iter 98 3468833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385426 ↔ P 3468833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 385426 ≠ iter k 3468833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 167: u = 7 + 167*8 = 1343, B = 773650, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 773650 = 1 ∧ iter 145 6962849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773650 ↔ P 6962849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 65351. -/
theorem cell2_meet : iter 21 773650 = iter 21 6962849 := by
  decide +kernel
/-- Cell 3 at j = 167: u = 11 + 167*16 = 2683, B = 1545490, arrivals 108/108. -/
theorem cell3_arrivals :
    iter 108 1545490 = 1 ∧ iter 108 13909409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1545490 ↔ P 13909409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 16319. -/
theorem cell3_meet : iter 24 1545490 = iter 24 13909409 := by
  decide +kernel
/-- Cell 4 at j = 167: u = 19 + 167*32 = 5363, B = 3089170, arrivals 212/128. -/
theorem cell4_arrivals :
    iter 212 3089170 = 1 ∧ iter 128 27802529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3089170 ↔ P 27802529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 211, value 2. -/
theorem cell4_meet : iter 211 3089170 = iter 211 27802529 := by
  decide +kernel
/-- Cell 5 at j = 167: u = 3 + 167*64 = 10691, B = 6158098, arrivals 124/148. -/
theorem cell5_arrivals :
    iter 124 6158098 = 1 ∧ iter 148 55422881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6158098 ↔ P 55422881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 6158098 = iter 147 55422881 := by
  decide +kernel
/-- Cell 6 at j = 167: u = 99 + 167*128 = 21475, B = 12369682, arrivals 122/111. -/
theorem cell6_arrivals :
    iter 122 12369682 = 1 ∧ iter 111 111327137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12369682 ↔ P 111327137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 12369682 ≠ iter k 111327137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 167: u = 35 + 167*256 = 42787, B = 24645394, arrivals 158/150. -/
theorem cell7_arrivals :
    iter 158 24645394 = 1 ∧ iter 150 221808545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24645394 ↔ P 221808545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 24645394 = iter 157 221808545 := by
  decide +kernel
/-- Cell 8 at j = 167: u = 419 + 167*512 = 85923, B = 49491730, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 49491730 = 1 ∧ iter 113 445425569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49491730 ↔ P 445425569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 74, value 1181. -/
theorem cell8_meet : iter 74 49491730 = iter 74 445425569 := by
  decide +kernel
/-- Cell 9 at j = 167: u = 675 + 167*1024 = 171683, B = 98889490, arrivals 106/133. -/
theorem cell9_arrivals :
    iter 106 98889490 = 1 ∧ iter 133 890005409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98889490 ↔ P 890005409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 98889490 ≠ iter k 890005409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 167: u = 163 + 167*2048 = 342179, B = 197095186, arrivals 107/115. -/
theorem cell10_arrivals :
    iter 107 197095186 = 1 ∧ iter 115 1773856673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197095186 ↔ P 1773856673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 2. -/
theorem cell10_meet : iter 114 197095186 = iter 114 1773856673 := by
  decide +kernel
/-- Cell 11 at j = 167: u = 1187 + 167*4096 = 685219, B = 394686226, arrivals 192/192. -/
theorem cell11_arrivals :
    iter 192 394686226 = 1 ∧ iter 192 3552176033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394686226 ↔ P 3552176033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 677423. -/
theorem cell11_meet : iter 71 394686226 = iter 71 3552176033 := by
  decide +kernel
/-- Cell 12 at j = 167: u = 7331 + 167*8192 = 1375395, B = 792227602, arrivals 117/144. -/
theorem cell12_arrivals :
    iter 117 792227602 = 1 ∧ iter 144 7130048417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792227602 ↔ P 7130048417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 792227602 ≠ iter k 7130048417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 167: u = 3235 + 167*16384 = 2739363, B = 1577873170, arrivals 99/99. -/
theorem cell13_arrivals :
    iter 99 1577873170 = 1 ∧ iter 99 14200858529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1577873170 ↔ P 14200858529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 5573. -/
theorem cell13_meet : iter 72 1577873170 = iter 72 14200858529 := by
  decide +kernel
/-- Cell 14 at j = 167: u = 11427 + 167*32768 = 5483683, B = 3158601490, arrivals 103/187. -/
theorem cell14_arrivals :
    iter 103 3158601490 = 1 ∧ iter 187 28427413409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3158601490 ↔ P 28427413409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 3158601490 = iter 186 28427413409 := by
  decide +kernel
/-- Cell 16 at j = 167: u = 27811 + 167*131072 = 21916835, B = 12624097042, arrivals 102/102. -/
theorem cell16_arrivals :
    iter 102 12624097042 = 1 ∧ iter 102 113616873377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12624097042 ↔ P 113616873377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 18744626. -/
theorem cell16_meet : iter 30 12624097042 = iter 30 113616873377 := by
  decide +kernel
/-- Cell 17 at j = 167: u = 224419 + 167*262144 = 44002467, B = 25345421074, arrivals 160/133. -/
theorem cell17_arrivals :
    iter 160 25345421074 = 1 ∧ iter 133 228108789665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25345421074 ↔ P 228108789665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 25345421074 ≠ iter k 228108789665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 167: u = 93347 + 167*524288 = 87649443, B = 50486079250, arrivals 153/137. -/
theorem cell18_arrivals :
    iter 153 50486079250 = 1 ∧ iter 137 454374713249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50486079250 ↔ P 454374713249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 50486079250 = iter 152 454374713249 := by
  decide +kernel
/-- Cell 28 at j = 167: u = 409824419 + 167*452984832 = 76058291363, B = 43809575825170, arrivals 250/269. -/
theorem cell28_arrivals :
    iter 250 43809575825170 = 1 ∧ iter 269 394286182426529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43809575825170 ↔ P 394286182426529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 43809575825170 ≠ iter k 394286182426529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 167: [1, 6, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 385426 ≠ iter k 3468833 ∧
    iter k 12369682 ≠ iter k 111327137 ∧
    iter k 98889490 ≠ iter k 890005409 ∧
    iter k 792227602 ≠ iter k 7130048417 ∧
    iter k 25345421074 ≠ iter k 228108789665 ∧
    iter k 43809575825170 ≠ iter k 394286182426529 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ167
