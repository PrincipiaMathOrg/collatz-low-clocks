set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2945.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2945, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2945 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2945.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2945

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










/-- Cell 0 at j = 2945: u = 0 + 2945*2 = 5890, B = 3392722, arrivals 144/90. -/
theorem cell0_arrivals :
    iter 144 3392722 = 1 ∧ iter 90 30534497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3392722 ↔ P 30534497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3392722 = iter 143 30534497 := by
  decide +kernel
/-- Cell 1 at j = 2945: u = 1 + 2945*4 = 11781, B = 6785938, arrivals 118/164. -/
theorem cell1_arrivals :
    iter 118 6785938 = 1 ∧ iter 164 61073441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6785938 ↔ P 61073441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6785938 = iter 163 61073441 := by
  decide +kernel
/-- Cell 2 at j = 2945: u = 7 + 2945*8 = 23567, B = 13574674, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 13574674 = 1 ∧ iter 100 122172065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13574674 ↔ P 122172065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 114797. -/
theorem cell2_meet : iter 37 13574674 = iter 37 122172065 := by
  decide +kernel
/-- Cell 3 at j = 2945: u = 11 + 2945*16 = 47131, B = 27147538, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 27147538 = 1 ∧ iter 93 244327841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27147538 ↔ P 244327841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 1154. -/
theorem cell3_meet : iter 70 27147538 = iter 70 244327841 := by
  decide +kernel
/-- Cell 4 at j = 2945: u = 19 + 2945*32 = 94259, B = 54293266, arrivals 113/167. -/
theorem cell4_arrivals :
    iter 113 54293266 = 1 ∧ iter 167 488639393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54293266 ↔ P 488639393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 54293266 = iter 166 488639393 := by
  decide +kernel
/-- Cell 5 at j = 2945: u = 3 + 2945*64 = 188483, B = 108566290, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 108566290 = 1 ∧ iter 149 977096609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108566290 ↔ P 977096609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 688574. -/
theorem cell5_meet : iter 39 108566290 = iter 39 977096609 := by
  decide +kernel
/-- Cell 6 at j = 2945: u = 99 + 2945*128 = 377059, B = 217186066, arrivals 150/169. -/
theorem cell6_arrivals :
    iter 150 217186066 = 1 ∧ iter 169 1954674593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217186066 ↔ P 1954674593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 217186066 ≠ iter k 1954674593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2945: u = 35 + 2945*256 = 753955, B = 434278162, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 434278162 = 1 ∧ iter 170 3908503457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434278162 ↔ P 3908503457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 65215280. -/
theorem cell7_meet : iter 17 434278162 = iter 17 3908503457 := by
  decide +kernel
/-- Cell 8 at j = 2945: u = 419 + 2945*512 = 1508259, B = 868757266, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 868757266 = 1 ∧ iter 179 7818815393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868757266 ↔ P 7818815393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 371507330. -/
theorem cell8_meet : iter 25 868757266 = iter 25 7818815393 := by
  decide +kernel
/-- Cell 9 at j = 2945: u = 675 + 2945*1024 = 3016355, B = 1737420562, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1737420562 = 1 ∧ iter 118 15636785057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1737420562 ↔ P 15636785057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 2333. -/
theorem cell9_meet : iter 94 1737420562 = iter 94 15636785057 := by
  decide +kernel
/-- Cell 10 at j = 2945: u = 163 + 2945*2048 = 6031523, B = 3474157330, arrivals 173/154. -/
theorem cell10_arrivals :
    iter 173 3474157330 = 1 ∧ iter 154 31267415969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3474157330 ↔ P 31267415969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3474157330 ≠ iter k 31267415969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2945: u = 1187 + 2945*4096 = 12063907, B = 6948810514, arrivals 212/147. -/
theorem cell11_arrivals :
    iter 212 6948810514 = 1 ∧ iter 147 62539294625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6948810514 ↔ P 62539294625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6948810514 ≠ iter k 62539294625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2945: u = 7331 + 2945*8192 = 24132771, B = 13900476178, arrivals 110/156. -/
theorem cell12_arrivals :
    iter 110 13900476178 = 1 ∧ iter 156 125104285601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13900476178 ↔ P 125104285601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 13900476178 = iter 155 125104285601 := by
  decide +kernel
/-- Cell 13 at j = 2945: u = 3235 + 2945*16384 = 48254115, B = 27794370322, arrivals 214/298. -/
theorem cell13_arrivals :
    iter 214 27794370322 = 1 ∧ iter 298 250149332897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27794370322 ↔ P 250149332897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 297, value 2. -/
theorem cell13_meet : iter 297 27794370322 = iter 297 250149332897 := by
  decide +kernel
/-- Cell 14 at j = 2945: u = 11427 + 2945*32768 = 96513187, B = 55591595794, arrivals 177/158. -/
theorem cell14_arrivals :
    iter 177 55591595794 = 1 ∧ iter 158 500324362145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55591595794 ↔ P 500324362145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55591595794 ≠ iter k 500324362145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2945: u = 27811 + 2945*131072 = 386034851, B = 222356074258, arrivals 179/141. -/
theorem cell16_arrivals :
    iter 179 222356074258 = 1 ∧ iter 141 2001204668321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222356074258 ↔ P 2001204668321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 222356074258 = iter 178 2001204668321 := by
  decide +kernel
/-- Cell 17 at j = 2945: u = 224419 + 2945*262144 = 772238499, B = 444809375506, arrivals 226/161. -/
theorem cell17_arrivals :
    iter 226 444809375506 = 1 ∧ iter 161 4003284379553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444809375506 ↔ P 4003284379553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 444809375506 ≠ iter k 4003284379553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2945: u = 93347 + 2945*524288 = 1544121507, B = 889413988114, arrivals 181/162. -/
theorem cell18_arrivals :
    iter 181 889413988114 = 1 ∧ iter 162 8004725893025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889413988114 ↔ P 8004725893025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 889413988114 ≠ iter k 8004725893025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2945: u = 409824419 + 2945*452984832 = 1334450154659, B = 768643289083666, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 768643289083666 = 1 ∧ iter 262 6917789601752993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768643289083666 ↔ P 6917789601752993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 12868680485. -/
theorem cell28_meet : iter 65 768643289083666 = iter 65 6917789601752993 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2945: [6, 10, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 217186066 ≠ iter k 1954674593 ∧
    iter k 3474157330 ≠ iter k 31267415969 ∧
    iter k 6948810514 ≠ iter k 62539294625 ∧
    iter k 55591595794 ≠ iter k 500324362145 ∧
    iter k 444809375506 ≠ iter k 4003284379553 ∧
    iter k 889413988114 ≠ iter k 8004725893025 :=
  ⟨cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2945
