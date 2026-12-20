set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1048.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1048, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1048 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1048.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1048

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










/-- Cell 0 at j = 1048: u = 0 + 1048*2 = 2096, B = 1207378, arrivals 152/144. -/
theorem cell0_arrivals :
    iter 152 1207378 = 1 ∧ iter 144 10866401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207378 ↔ P 10866401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 1207378 = iter 151 10866401 := by
  decide +kernel
/-- Cell 1 at j = 1048: u = 1 + 1048*4 = 4193, B = 2415250, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 2415250 = 1 ∧ iter 153 21737249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415250 ↔ P 21737249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 16139. -/
theorem cell1_meet : iter 31 2415250 = iter 31 21737249 := by
  decide +kernel
/-- Cell 2 at j = 1048: u = 7 + 1048*8 = 8391, B = 4833298, arrivals 78/162. -/
theorem cell2_arrivals :
    iter 78 4833298 = 1 ∧ iter 162 43499681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4833298 ↔ P 43499681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 4833298 = iter 161 43499681 := by
  decide +kernel
/-- Cell 3 at j = 1048: u = 11 + 1048*16 = 16779, B = 9664786, arrivals 90/101. -/
theorem cell3_arrivals :
    iter 90 9664786 = 1 ∧ iter 101 86983073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9664786 ↔ P 86983073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9664786 ≠ iter k 86983073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1048: u = 19 + 1048*32 = 33555, B = 19327762, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 19327762 = 1 ∧ iter 137 173949857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19327762 ↔ P 173949857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 14546. -/
theorem cell4_meet : iter 50 19327762 = iter 50 173949857 := by
  decide +kernel
/-- Cell 5 at j = 1048: u = 3 + 1048*64 = 67075, B = 38635282, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 38635282 = 1 ∧ iter 92 347717537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38635282 ↔ P 347717537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 4895300. -/
theorem cell5_meet : iter 22 38635282 = iter 22 347717537 := by
  decide +kernel
/-- Cell 6 at j = 1048: u = 99 + 1048*128 = 134243, B = 77324050, arrivals 69/158. -/
theorem cell6_arrivals :
    iter 69 77324050 = 1 ∧ iter 158 695916449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77324050 ↔ P 695916449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 77324050 ≠ iter k 695916449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1048: u = 35 + 1048*256 = 268323, B = 154554130, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 154554130 = 1 ∧ iter 102 1390987169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154554130 ↔ P 1390987169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15472865. -/
theorem cell7_meet : iter 16 154554130 = iter 16 1390987169 := by
  decide +kernel
/-- Cell 8 at j = 1048: u = 419 + 1048*512 = 536995, B = 309309202, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 309309202 = 1 ∧ iter 179 2783782817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309309202 ↔ P 2783782817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 23224385. -/
theorem cell8_meet : iter 18 309309202 = iter 18 2783782817 := by
  decide +kernel
/-- Cell 9 at j = 1048: u = 675 + 1048*1024 = 1073827, B = 618524434, arrivals 107/96. -/
theorem cell9_arrivals :
    iter 107 618524434 = 1 ∧ iter 96 5566719905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618524434 ↔ P 5566719905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 618524434 ≠ iter k 5566719905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1048: u = 163 + 1048*2048 = 2146467, B = 1236365074, arrivals 89/181. -/
theorem cell10_arrivals :
    iter 89 1236365074 = 1 ∧ iter 181 11127285665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236365074 ↔ P 11127285665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1236365074 = iter 180 11127285665 := by
  decide +kernel
/-- Cell 11 at j = 1048: u = 1187 + 1048*4096 = 4293795, B = 2473226002, arrivals 163/209. -/
theorem cell11_arrivals :
    iter 163 2473226002 = 1 ∧ iter 209 22259034017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2473226002 ↔ P 22259034017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 2473226002 = iter 208 22259034017 := by
  decide +kernel
/-- Cell 12 at j = 1048: u = 7331 + 1048*8192 = 8592547, B = 4949307154, arrivals 110/202. -/
theorem cell12_arrivals :
    iter 110 4949307154 = 1 ∧ iter 202 44543764385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4949307154 ↔ P 44543764385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 4949307154 = iter 201 44543764385 := by
  decide +kernel
/-- Cell 13 at j = 1048: u = 3235 + 1048*16384 = 17173667, B = 9892032274, arrivals 184/333. -/
theorem cell13_arrivals :
    iter 184 9892032274 = 1 ∧ iter 333 89028290465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9892032274 ↔ P 89028290465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9892032274 ≠ iter k 89028290465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1048: u = 11427 + 1048*32768 = 34352291, B = 19786919698, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 19786919698 = 1 ∧ iter 166 178082277281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19786919698 ↔ P 178082277281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 82, value 49754. -/
theorem cell14_meet : iter 82 19786919698 = iter 82 178082277281 := by
  decide +kernel
/-- Cell 16 at j = 1048: u = 27811 + 1048*131072 = 137391267, B = 79137369874, arrivals 160/114. -/
theorem cell16_arrivals :
    iter 160 79137369874 = 1 ∧ iter 114 712236328865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79137369874 ↔ P 712236328865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 159, value 2. -/
theorem cell16_meet : iter 159 79137369874 = iter 159 712236328865 := by
  decide +kernel
/-- Cell 17 at j = 1048: u = 224419 + 1048*262144 = 274951331, B = 158371966738, arrivals 207/207. -/
theorem cell17_arrivals :
    iter 207 158371966738 = 1 ∧ iter 207 1425347700641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158371966738 ↔ P 1425347700641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 30305. -/
theorem cell17_meet : iter 119 158371966738 = iter 119 1425347700641 := by
  decide +kernel
/-- Cell 18 at j = 1048: u = 93347 + 1048*524288 = 549547171, B = 316539170578, arrivals 97/162. -/
theorem cell18_arrivals :
    iter 97 316539170578 = 1 ∧ iter 162 2848852535201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316539170578 ↔ P 2848852535201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 316539170578 ≠ iter k 2848852535201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1048: u = 409824419 + 1048*452984832 = 475137928355, B = 273679446732562, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 273679446732562 = 1 ∧ iter 267 2463115020593057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273679446732562 ↔ P 2463115020593057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 48216418274. -/
theorem cell28_meet : iter 41 273679446732562 = iter 41 2463115020593057 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1048: [3, 6, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9664786 ≠ iter k 86983073 ∧
    iter k 77324050 ≠ iter k 695916449 ∧
    iter k 618524434 ≠ iter k 5566719905 ∧
    iter k 9892032274 ≠ iter k 89028290465 ∧
    iter k 316539170578 ≠ iter k 2848852535201 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1048
