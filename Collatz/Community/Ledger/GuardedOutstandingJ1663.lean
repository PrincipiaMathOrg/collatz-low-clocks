set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1663.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1663, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1663 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1663.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1663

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










/-- Cell 0 at j = 1663: u = 0 + 1663*2 = 3326, B = 1915858, arrivals 113/86. -/
theorem cell0_arrivals :
    iter 113 1915858 = 1 ∧ iter 86 17242721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1915858 ↔ P 17242721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1915858 ≠ iter k 17242721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1663: u = 1 + 1663*4 = 6653, B = 3832210, arrivals 57/122. -/
theorem cell1_arrivals :
    iter 57 3832210 = 1 ∧ iter 122 34489889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3832210 ↔ P 34489889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3832210 ≠ iter k 34489889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1663: u = 7 + 1663*8 = 13311, B = 7667218, arrivals 77/207. -/
theorem cell2_arrivals :
    iter 77 7667218 = 1 ∧ iter 207 69004961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7667218 ↔ P 69004961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 206, value 2. -/
theorem cell2_meet : iter 206 7667218 = iter 206 69004961 := by
  decide +kernel
/-- Cell 3 at j = 1663: u = 11 + 1663*16 = 26619, B = 15332626, arrivals 86/124. -/
theorem cell3_arrivals :
    iter 86 15332626 = 1 ∧ iter 124 137993633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15332626 ↔ P 137993633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 15332626 = iter 123 137993633 := by
  decide +kernel
/-- Cell 4 at j = 1663: u = 19 + 1663*32 = 53235, B = 30663442, arrivals 144/139. -/
theorem cell4_arrivals :
    iter 144 30663442 = 1 ∧ iter 139 275970977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30663442 ↔ P 275970977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30663442 ≠ iter k 275970977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1663: u = 3 + 1663*64 = 106435, B = 61306642, arrivals 140/145. -/
theorem cell5_arrivals :
    iter 140 61306642 = 1 ∧ iter 145 551759777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61306642 ↔ P 551759777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61306642 ≠ iter k 551759777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1663: u = 99 + 1663*128 = 212963, B = 122666770, arrivals 92/89. -/
theorem cell6_arrivals :
    iter 92 122666770 = 1 ∧ iter 89 1104000929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122666770 ↔ P 1104000929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 122666770 ≠ iter k 1104000929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1663: u = 35 + 1663*256 = 425763, B = 245239570, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 245239570 = 1 ∧ iter 174 2207156129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245239570 ↔ P 2207156129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 55241210. -/
theorem cell7_meet : iter 18 245239570 = iter 18 2207156129 := by
  decide +kernel
/-- Cell 8 at j = 1663: u = 419 + 1663*512 = 851875, B = 490680082, arrivals 91/167. -/
theorem cell8_arrivals :
    iter 91 490680082 = 1 ∧ iter 167 4416120737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490680082 ↔ P 4416120737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 166, value 2. -/
theorem cell8_meet : iter 166 490680082 = iter 166 4416120737 := by
  decide +kernel
/-- Cell 9 at j = 1663: u = 675 + 1663*1024 = 1703587, B = 981266194, arrivals 206/206. -/
theorem cell9_arrivals :
    iter 206 981266194 = 1 ∧ iter 206 8831395745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981266194 ↔ P 8831395745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 5532095. -/
theorem cell9_meet : iter 36 981266194 = iter 36 8831395745 := by
  decide +kernel
/-- Cell 10 at j = 1663: u = 163 + 1663*2048 = 3405987, B = 1961848594, arrivals 161/161. -/
theorem cell10_arrivals :
    iter 161 1961848594 = 1 ∧ iter 161 17656637345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1961848594 ↔ P 17656637345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 12656. -/
theorem cell10_meet : iter 106 1961848594 = iter 106 17656637345 := by
  decide +kernel
/-- Cell 11 at j = 1663: u = 1187 + 1663*4096 = 6812835, B = 3924193042, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3924193042 = 1 ∧ iter 146 35317737377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3924193042 ↔ P 35317737377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 602. -/
theorem cell11_meet : iter 132 3924193042 = iter 132 35317737377 := by
  decide +kernel
/-- Cell 12 at j = 1663: u = 7331 + 1663*8192 = 13630627, B = 7851241234, arrivals 217/147. -/
theorem cell12_arrivals :
    iter 217 7851241234 = 1 ∧ iter 147 70661171105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7851241234 ↔ P 70661171105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 216, value 2. -/
theorem cell12_meet : iter 216 7851241234 = iter 216 70661171105 := by
  decide +kernel
/-- Cell 13 at j = 1663: u = 3235 + 1663*16384 = 27249827, B = 15695900434, arrivals 172/164. -/
theorem cell13_arrivals :
    iter 172 15695900434 = 1 ∧ iter 164 141263103905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15695900434 ↔ P 141263103905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 15695900434 = iter 171 141263103905 := by
  decide +kernel
/-- Cell 14 at j = 1663: u = 11427 + 1663*32768 = 54504611, B = 31394656018, arrivals 219/154. -/
theorem cell14_arrivals :
    iter 219 31394656018 = 1 ∧ iter 154 282551904161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31394656018 ↔ P 282551904161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31394656018 ≠ iter k 282551904161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1663: u = 27811 + 1663*131072 = 218000547, B = 125568315154, arrivals 232/167. -/
theorem cell16_arrivals :
    iter 232 125568315154 = 1 ∧ iter 167 1130114836385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125568315154 ↔ P 1130114836385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 125568315154 ≠ iter k 1130114836385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1663: u = 224419 + 1663*262144 = 436169891, B = 251233857298, arrivals 138/176. -/
theorem cell17_arrivals :
    iter 138 251233857298 = 1 ∧ iter 176 2261104715681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251233857298 ↔ P 2261104715681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 251233857298 = iter 175 2261104715681 := by
  decide +kernel
/-- Cell 18 at j = 1663: u = 93347 + 1663*524288 = 871984291, B = 502262951698, arrivals 177/242. -/
theorem cell18_arrivals :
    iter 177 502262951698 = 1 ∧ iter 242 4520366565281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502262951698 ↔ P 4520366565281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 502262951698 ≠ iter k 4520366565281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1663: u = 409824419 + 1663*452984832 = 753723600035, B = 434144793620242, arrivals 277/277. -/
theorem cell28_arrivals :
    iter 277 434144793620242 = 1 ∧ iter 277 3907303142582177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434144793620242 ↔ P 3907303142582177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 28682607350. -/
theorem cell28_meet : iter 44 434144793620242 = iter 44 3907303142582177 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1663: [0, 1, 4, 5, 6, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1915858 ≠ iter k 17242721 ∧
    iter k 3832210 ≠ iter k 34489889 ∧
    iter k 30663442 ≠ iter k 275970977 ∧
    iter k 61306642 ≠ iter k 551759777 ∧
    iter k 122666770 ≠ iter k 1104000929 ∧
    iter k 31394656018 ≠ iter k 282551904161 ∧
    iter k 125568315154 ≠ iter k 1130114836385 ∧
    iter k 502262951698 ≠ iter k 4520366565281 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1663
