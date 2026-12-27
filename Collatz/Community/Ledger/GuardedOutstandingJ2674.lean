set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2674.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2674, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2674 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2674.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2674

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










/-- Cell 0 at j = 2674: u = 0 + 2674*2 = 5348, B = 3080530, arrivals 90/174. -/
theorem cell0_arrivals :
    iter 90 3080530 = 1 ∧ iter 174 27724769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3080530 ↔ P 27724769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3080530 = iter 173 27724769 := by
  decide +kernel
/-- Cell 1 at j = 2674: u = 1 + 2674*4 = 10697, B = 6161554, arrivals 129/110. -/
theorem cell1_arrivals :
    iter 129 6161554 = 1 ∧ iter 110 55453985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6161554 ↔ P 55453985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6161554 ≠ iter k 55453985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2674: u = 7 + 2674*8 = 21399, B = 12325906, arrivals 73/149. -/
theorem cell2_arrivals :
    iter 73 12325906 = 1 ∧ iter 149 110933153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12325906 ↔ P 110933153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12325906 = iter 148 110933153 := by
  decide +kernel
/-- Cell 3 at j = 2674: u = 11 + 2674*16 = 42795, B = 24650002, arrivals 158/150. -/
theorem cell3_arrivals :
    iter 158 24650002 = 1 ∧ iter 150 221850017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24650002 ↔ P 221850017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 24650002 = iter 157 221850017 := by
  decide +kernel
/-- Cell 4 at j = 2674: u = 19 + 2674*32 = 85587, B = 49298194, arrivals 151/159. -/
theorem cell4_arrivals :
    iter 151 49298194 = 1 ∧ iter 159 443683745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49298194 ↔ P 443683745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 49298194 = iter 158 443683745 := by
  decide +kernel
/-- Cell 5 at j = 2674: u = 3 + 2674*64 = 171139, B = 98576146, arrivals 144/152. -/
theorem cell5_arrivals :
    iter 144 98576146 = 1 ∧ iter 152 887185313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98576146 ↔ P 887185313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 98576146 = iter 151 887185313 := by
  decide +kernel
/-- Cell 6 at j = 2674: u = 99 + 2674*128 = 342371, B = 197205778, arrivals 129/96. -/
theorem cell6_arrivals :
    iter 129 197205778 = 1 ∧ iter 96 1774852001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197205778 ↔ P 1774852001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 197205778 ≠ iter k 1774852001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2674: u = 35 + 2674*256 = 684579, B = 394317586, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 394317586 = 1 ∧ iter 154 3548858273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394317586 ↔ P 3548858273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 71, value 929. -/
theorem cell7_meet : iter 71 394317586 = iter 71 3548858273 := by
  decide +kernel
/-- Cell 8 at j = 2674: u = 419 + 2674*512 = 1369507, B = 788836114, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 788836114 = 1 ∧ iter 82 7099525025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788836114 ↔ P 7099525025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 133266404. -/
theorem cell8_meet : iter 20 788836114 = iter 20 7099525025 := by
  decide +kernel
/-- Cell 9 at j = 2674: u = 675 + 2674*1024 = 2738851, B = 1577578258, arrivals 137/156. -/
theorem cell9_arrivals :
    iter 137 1577578258 = 1 ∧ iter 156 14198204321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1577578258 ↔ P 14198204321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1577578258 ≠ iter k 14198204321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2674: u = 163 + 2674*2048 = 5476515, B = 3154472722, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 3154472722 = 1 ∧ iter 100 28390254497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3154472722 ↔ P 28390254497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 937829. -/
theorem cell10_meet : iter 45 3154472722 = iter 45 28390254497 := by
  decide +kernel
/-- Cell 11 at j = 2674: u = 1187 + 2674*4096 = 10953891, B = 6309441298, arrivals 120/223. -/
theorem cell11_arrivals :
    iter 120 6309441298 = 1 ∧ iter 223 56784971681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6309441298 ↔ P 56784971681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6309441298 ≠ iter k 56784971681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2674: u = 7331 + 2674*8192 = 21912739, B = 12621737746, arrivals 159/121. -/
theorem cell12_arrivals :
    iter 159 12621737746 = 1 ∧ iter 121 113595639713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12621737746 ↔ P 113595639713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 12621737746 = iter 158 113595639713 := by
  decide +kernel
/-- Cell 13 at j = 2674: u = 3235 + 2674*16384 = 43814051, B = 25236893458, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 25236893458 = 1 ∧ iter 168 227132041121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25236893458 ↔ P 227132041121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 133688. -/
theorem cell13_meet : iter 73 25236893458 = iter 73 227132041121 := by
  decide +kernel
/-- Cell 14 at j = 2674: u = 11427 + 2674*32768 = 87633059, B = 50476642066, arrivals 191/161. -/
theorem cell14_arrivals :
    iter 191 50476642066 = 1 ∧ iter 161 454289778593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50476642066 ↔ P 454289778593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 50476642066 = iter 190 454289778593 := by
  decide +kernel
/-- Cell 16 at j = 2674: u = 27811 + 2674*131072 = 350514339, B = 201896259346, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 201896259346 = 1 ∧ iter 171 1817066334113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201896259346 ↔ P 1817066334113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 126470288. -/
theorem cell16_meet : iter 36 201896259346 = iter 36 1817066334113 := by
  decide +kernel
/-- Cell 17 at j = 2674: u = 224419 + 2674*262144 = 701197475, B = 403889745682, arrivals 156/191. -/
theorem cell17_arrivals :
    iter 156 403889745682 = 1 ∧ iter 191 3635007711137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403889745682 ↔ P 3635007711137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 403889745682 ≠ iter k 3635007711137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2674: u = 93347 + 2674*524288 = 1402039459, B = 807574728466, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 807574728466 = 1 ∧ iter 192 7268172556193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807574728466 ↔ P 7268172556193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 39161. -/
theorem cell18_meet : iter 140 807574728466 = iter 140 7268172556193 := by
  decide +kernel
/-- Cell 28 at j = 2674: u = 409824419 + 2674*452984832 = 1211691265187, B = 697934168747794, arrivals 216/235. -/
theorem cell28_arrivals :
    iter 216 697934168747794 = 1 ∧ iter 235 6281407518730145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697934168747794 ↔ P 6281407518730145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 697934168747794 ≠ iter k 6281407518730145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2674: [1, 6, 9, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6161554 ≠ iter k 55453985 ∧
    iter k 197205778 ≠ iter k 1774852001 ∧
    iter k 1577578258 ≠ iter k 14198204321 ∧
    iter k 6309441298 ≠ iter k 56784971681 ∧
    iter k 403889745682 ≠ iter k 3635007711137 ∧
    iter k 697934168747794 ≠ iter k 6281407518730145 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2674
