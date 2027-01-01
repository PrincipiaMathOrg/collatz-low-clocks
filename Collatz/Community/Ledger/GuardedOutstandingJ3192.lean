set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3192.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3192, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3192 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3192.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3192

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










/-- Cell 0 at j = 3192: u = 0 + 3192*2 = 6384, B = 3677266, arrivals 133/141. -/
theorem cell0_arrivals :
    iter 133 3677266 = 1 ∧ iter 141 33095393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3677266 ↔ P 33095393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3677266 = iter 140 33095393 := by
  decide +kernel
/-- Cell 1 at j = 3192: u = 1 + 3192*4 = 12769, B = 7355026, arrivals 115/134. -/
theorem cell1_arrivals :
    iter 115 7355026 = 1 ∧ iter 134 66195233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7355026 ↔ P 66195233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7355026 ≠ iter k 66195233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3192: u = 7 + 3192*8 = 25543, B = 14712850, arrivals 97/116. -/
theorem cell2_arrivals :
    iter 97 14712850 = 1 ∧ iter 116 132415649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14712850 ↔ P 132415649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14712850 ≠ iter k 132415649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3192: u = 11 + 3192*16 = 51083, B = 29423890, arrivals 174/136. -/
theorem cell3_arrivals :
    iter 174 29423890 = 1 ∧ iter 136 264815009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29423890 ↔ P 264815009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 29423890 = iter 173 264815009 := by
  decide +kernel
/-- Cell 4 at j = 3192: u = 19 + 3192*32 = 102163, B = 58845970, arrivals 118/137. -/
theorem cell4_arrivals :
    iter 118 58845970 = 1 ∧ iter 137 529613729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58845970 ↔ P 529613729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58845970 ≠ iter k 529613729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3192: u = 3 + 3192*64 = 204291, B = 117671698, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 117671698 = 1 ∧ iter 146 1059045281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117671698 ↔ P 1059045281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 43193. -/
theorem cell5_meet : iter 97 117671698 = iter 97 1059045281 := by
  decide +kernel
/-- Cell 6 at j = 3192: u = 99 + 3192*128 = 408675, B = 235396882, arrivals 177/147. -/
theorem cell6_arrivals :
    iter 177 235396882 = 1 ∧ iter 147 2118571937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235396882 ↔ P 2118571937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 235396882 = iter 176 2118571937 := by
  decide +kernel
/-- Cell 7 at j = 3192: u = 35 + 3192*256 = 817187, B = 470699794, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 470699794 = 1 ∧ iter 121 4236298145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470699794 ↔ P 4236298145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47123129. -/
theorem cell7_meet : iter 16 470699794 = iter 16 4236298145 := by
  decide +kernel
/-- Cell 8 at j = 3192: u = 419 + 3192*512 = 1634723, B = 941600530, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 941600530 = 1 ∧ iter 103 8474404769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941600530 ↔ P 8474404769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 70699781. -/
theorem cell8_meet : iter 18 941600530 = iter 18 8474404769 := by
  decide +kernel
/-- Cell 9 at j = 3192: u = 675 + 3192*1024 = 3269283, B = 1883107090, arrivals 85/85. -/
theorem cell9_arrivals :
    iter 85 1883107090 = 1 ∧ iter 85 16947963809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1883107090 ↔ P 16947963809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 2239400. -/
theorem cell9_meet : iter 43 1883107090 = iter 43 16947963809 := by
  decide +kernel
/-- Cell 10 at j = 3192: u = 163 + 3192*2048 = 6537379, B = 3765530386, arrivals 143/181. -/
theorem cell10_arrivals :
    iter 143 3765530386 = 1 ∧ iter 181 33889773473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3765530386 ↔ P 33889773473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3765530386 = iter 180 33889773473 := by
  decide +kernel
/-- Cell 11 at j = 3192: u = 1187 + 3192*4096 = 13075619, B = 7531556626, arrivals 79/136. -/
theorem cell11_arrivals :
    iter 79 7531556626 = 1 ∧ iter 136 67784009633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7531556626 ↔ P 67784009633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7531556626 ≠ iter k 67784009633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3192: u = 7331 + 3192*8192 = 26156195, B = 15065968402, arrivals 202/145. -/
theorem cell12_arrivals :
    iter 202 15065968402 = 1 ∧ iter 145 135593715617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15065968402 ↔ P 135593715617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15065968402 ≠ iter k 135593715617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3192: u = 3235 + 3192*16384 = 52300963, B = 30125354770, arrivals 165/206. -/
theorem cell13_arrivals :
    iter 165 30125354770 = 1 ∧ iter 206 271128192929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30125354770 ↔ P 271128192929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30125354770 ≠ iter k 271128192929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3192: u = 11427 + 3192*32768 = 104606883, B = 60253564690, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 60253564690 = 1 ∧ iter 185 542282082209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60253564690 ↔ P 542282082209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 2391158. -/
theorem cell14_meet : iter 59 60253564690 = iter 59 542282082209 := by
  decide +kernel
/-- Cell 16 at j = 3192: u = 27811 + 3192*131072 = 418409635, B = 241003949842, arrivals 157/168. -/
theorem cell16_arrivals :
    iter 157 241003949842 = 1 ∧ iter 168 2169035548577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241003949842 ↔ P 2169035548577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 241003949842 ≠ iter k 2169035548577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3192: u = 224419 + 3192*262144 = 836988067, B = 482105126674, arrivals 112/226. -/
theorem cell17_arrivals :
    iter 112 482105126674 = 1 ∧ iter 226 4338946140065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482105126674 ↔ P 4338946140065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 482105126674 = iter 225 4338946140065 := by
  decide +kernel
/-- Cell 18 at j = 3192: u = 93347 + 3192*524288 = 1673620643, B = 964005490450, arrivals 132/159. -/
theorem cell18_arrivals :
    iter 132 964005490450 = 1 ∧ iter 159 8676049414049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964005490450 ↔ P 8676049414049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 964005490450 ≠ iter k 8676049414049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3192: u = 409824419 + 3192*452984832 = 1446337408163, B = 833090347101970, arrivals 194/156. -/
theorem cell28_arrivals :
    iter 194 833090347101970 = 1 ∧ iter 156 7497813123917729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833090347101970 ↔ P 7497813123917729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 833090347101970 = iter 193 7497813123917729 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3192: [1, 2, 4, 11, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7355026 ≠ iter k 66195233 ∧
    iter k 14712850 ≠ iter k 132415649 ∧
    iter k 58845970 ≠ iter k 529613729 ∧
    iter k 7531556626 ≠ iter k 67784009633 ∧
    iter k 15065968402 ≠ iter k 135593715617 ∧
    iter k 30125354770 ≠ iter k 271128192929 ∧
    iter k 241003949842 ≠ iter k 2169035548577 ∧
    iter k 964005490450 ≠ iter k 8676049414049 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3192
