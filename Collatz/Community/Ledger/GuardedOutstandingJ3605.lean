set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3605.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3605, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3605 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3605.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3605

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










/-- Cell 0 at j = 3605: u = 0 + 3605*2 = 7210, B = 4153042, arrivals 57/149. -/
theorem cell0_arrivals :
    iter 57 4153042 = 1 ∧ iter 149 37377377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4153042 ↔ P 37377377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4153042 = iter 148 37377377 := by
  decide +kernel
/-- Cell 1 at j = 3605: u = 1 + 3605*4 = 14421, B = 8306578, arrivals 131/123. -/
theorem cell1_arrivals :
    iter 131 8306578 = 1 ∧ iter 123 74759201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8306578 ↔ P 74759201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8306578 = iter 130 74759201 := by
  decide +kernel
/-- Cell 2 at j = 3605: u = 7 + 3605*8 = 28847, B = 16615954, arrivals 108/140. -/
theorem cell2_arrivals :
    iter 108 16615954 = 1 ∧ iter 140 149543585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16615954 ↔ P 149543585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16615954 = iter 139 149543585 := by
  decide +kernel
/-- Cell 3 at j = 3605: u = 11 + 3605*16 = 57691, B = 33230098, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 33230098 = 1 ∧ iter 152 299070881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33230098 ↔ P 299070881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 182. -/
theorem cell3_meet : iter 92 33230098 = iter 92 299070881 := by
  decide +kernel
/-- Cell 4 at j = 3605: u = 19 + 3605*32 = 115379, B = 66458386, arrivals 180/153. -/
theorem cell4_arrivals :
    iter 180 66458386 = 1 ∧ iter 153 598125473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66458386 ↔ P 598125473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66458386 ≠ iter k 598125473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3605: u = 3 + 3605*64 = 230723, B = 132896530, arrivals 227/135. -/
theorem cell5_arrivals :
    iter 227 132896530 = 1 ∧ iter 135 1196068769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132896530 ↔ P 1196068769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 226, value 2. -/
theorem cell5_meet : iter 226 132896530 = iter 226 1196068769 := by
  decide +kernel
/-- Cell 6 at j = 3605: u = 99 + 3605*128 = 461539, B = 265846546, arrivals 174/155. -/
theorem cell6_arrivals :
    iter 174 265846546 = 1 ∧ iter 155 2392618913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265846546 ↔ P 2392618913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 265846546 ≠ iter k 2392618913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3605: u = 35 + 3605*256 = 922915, B = 531599122, arrivals 148/137. -/
theorem cell7_arrivals :
    iter 148 531599122 = 1 ∧ iter 137 4784392097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531599122 ↔ P 4784392097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 531599122 ≠ iter k 4784392097 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3605: u = 419 + 3605*512 = 1846179, B = 1063399186, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1063399186 = 1 ∧ iter 130 9570592673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063399186 ↔ P 9570592673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 44912810. -/
theorem cell8_meet : iter 22 1063399186 = iter 22 9570592673 := by
  decide +kernel
/-- Cell 9 at j = 3605: u = 675 + 3605*1024 = 3692195, B = 2126704402, arrivals 177/115. -/
theorem cell9_arrivals :
    iter 177 2126704402 = 1 ∧ iter 115 19140339617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2126704402 ↔ P 19140339617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2126704402 = iter 176 19140339617 := by
  decide +kernel
/-- Cell 10 at j = 3605: u = 163 + 3605*2048 = 7383203, B = 4252725010, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 4252725010 = 1 ∧ iter 178 38274525089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4252725010 ↔ P 38274525089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 57606491. -/
theorem cell10_meet : iter 49 4252725010 = iter 49 38274525089 := by
  decide +kernel
/-- Cell 11 at j = 3605: u = 1187 + 3605*4096 = 14767267, B = 8505945874, arrivals 103/141. -/
theorem cell11_arrivals :
    iter 103 8505945874 = 1 ∧ iter 141 76553512865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8505945874 ↔ P 76553512865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8505945874 = iter 140 76553512865 := by
  decide +kernel
/-- Cell 12 at j = 3605: u = 7331 + 3605*8192 = 29539491, B = 17014746898, arrivals 202/118. -/
theorem cell12_arrivals :
    iter 202 17014746898 = 1 ∧ iter 118 153132722081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17014746898 ↔ P 153132722081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 17014746898 = iter 201 153132722081 := by
  decide +kernel
/-- Cell 13 at j = 3605: u = 3235 + 3605*16384 = 59067555, B = 34022911762, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 34022911762 = 1 ∧ iter 154 306206205857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34022911762 ↔ P 306206205857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 47952830. -/
theorem cell13_meet : iter 38 34022911762 = iter 38 306206205857 := by
  decide +kernel
/-- Cell 14 at j = 3605: u = 11427 + 3605*32768 = 118140067, B = 68048678674, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 68048678674 = 1 ∧ iter 204 612438108065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68048678674 ↔ P 612438108065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 863187131. -/
theorem cell14_meet : iter 38 68048678674 = iter 38 612438108065 := by
  decide +kernel
/-- Cell 16 at j = 3605: u = 27811 + 3605*131072 = 472542371, B = 272184405778, arrivals 165/295. -/
theorem cell16_arrivals :
    iter 165 272184405778 = 1 ∧ iter 295 2449659652001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272184405778 ↔ P 2449659652001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 294, value 2. -/
theorem cell16_meet : iter 294 272184405778 = iter 294 2449659652001 := by
  decide +kernel
/-- Cell 17 at j = 3605: u = 224419 + 3605*262144 = 945253539, B = 544466038546, arrivals 334/193. -/
theorem cell17_arrivals :
    iter 334 544466038546 = 1 ∧ iter 193 4900194346913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544466038546 ↔ P 4900194346913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 544466038546 ≠ iter k 4900194346913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3605: u = 93347 + 3605*524288 = 1890151587, B = 1088727314194, arrivals 362/289. -/
theorem cell18_arrivals :
    iter 362 1088727314194 = 1 ∧ iter 289 9798545827745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088727314194 ↔ P 9798545827745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1088727314194 ≠ iter k 9798545827745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3605: u = 409824419 + 3605*452984832 = 1633420143779, B = 940850002816786, arrivals 213/180. -/
theorem cell28_arrivals :
    iter 213 940850002816786 = 1 ∧ iter 180 8467650025351073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940850002816786 ↔ P 8467650025351073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 940850002816786 ≠ iter k 8467650025351073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3605: [4, 6, 7, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 66458386 ≠ iter k 598125473 ∧
    iter k 265846546 ≠ iter k 2392618913 ∧
    iter k 531599122 ≠ iter k 4784392097 ∧
    iter k 544466038546 ≠ iter k 4900194346913 ∧
    iter k 1088727314194 ≠ iter k 9798545827745 ∧
    iter k 940850002816786 ≠ iter k 8467650025351073 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3605
