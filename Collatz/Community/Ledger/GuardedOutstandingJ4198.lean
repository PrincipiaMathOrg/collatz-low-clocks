set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4198.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4198, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4198 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4198.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4198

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










/-- Cell 0 at j = 4198: u = 0 + 4198*2 = 8396, B = 4836178, arrivals 81/135. -/
theorem cell0_arrivals :
    iter 81 4836178 = 1 ∧ iter 135 43525601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4836178 ↔ P 43525601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4836178 = iter 134 43525601 := by
  decide +kernel
/-- Cell 1 at j = 4198: u = 1 + 4198*4 = 16793, B = 9672850, arrivals 220/220. -/
theorem cell1_arrivals :
    iter 220 9672850 = 1 ∧ iter 220 87055649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9672850 ↔ P 87055649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 170390. -/
theorem cell1_meet : iter 93 9672850 = iter 93 87055649 := by
  decide +kernel
/-- Cell 2 at j = 4198: u = 7 + 4198*8 = 33591, B = 19348498, arrivals 129/164. -/
theorem cell2_arrivals :
    iter 129 19348498 = 1 ∧ iter 164 174136481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19348498 ↔ P 174136481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19348498 ≠ iter k 174136481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4198: u = 11 + 4198*16 = 67179, B = 38695186, arrivals 84/195. -/
theorem cell3_arrivals :
    iter 84 38695186 = 1 ∧ iter 195 348256673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38695186 ↔ P 348256673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38695186 ≠ iter k 348256673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4198: u = 19 + 4198*32 = 134355, B = 77388562, arrivals 177/104. -/
theorem cell4_arrivals :
    iter 177 77388562 = 1 ∧ iter 104 696497057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77388562 ↔ P 696497057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77388562 ≠ iter k 696497057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4198: u = 3 + 4198*64 = 268675, B = 154756882, arrivals 167/159. -/
theorem cell5_arrivals :
    iter 167 154756882 = 1 ∧ iter 159 1392811937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154756882 ↔ P 1392811937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 154756882 = iter 166 1392811937 := by
  decide +kernel
/-- Cell 6 at j = 4198: u = 99 + 4198*128 = 537443, B = 309567250, arrivals 160/236. -/
theorem cell6_arrivals :
    iter 160 309567250 = 1 ∧ iter 236 2786105249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309567250 ↔ P 2786105249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 235, value 2. -/
theorem cell6_meet : iter 235 309567250 = iter 235 2786105249 := by
  decide +kernel
/-- Cell 7 at j = 4198: u = 35 + 4198*256 = 1074723, B = 619040530, arrivals 180/88. -/
theorem cell7_arrivals :
    iter 180 619040530 = 1 ∧ iter 88 5571364769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619040530 ↔ P 5571364769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 619040530 = iter 179 5571364769 := by
  decide +kernel
/-- Cell 8 at j = 4198: u = 419 + 4198*512 = 2149795, B = 1238282002, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 1238282002 = 1 ∧ iter 162 11144538017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238282002 ↔ P 11144538017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 116, value 5690. -/
theorem cell8_meet : iter 116 1238282002 = iter 116 11144538017 := by
  decide +kernel
/-- Cell 9 at j = 4198: u = 675 + 4198*1024 = 4299427, B = 2476470034, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2476470034 = 1 ∧ iter 201 22288230305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2476470034 ↔ P 22288230305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 39757898. -/
theorem cell9_meet : iter 44 2476470034 = iter 44 22288230305 := by
  decide +kernel
/-- Cell 10 at j = 4198: u = 163 + 4198*2048 = 8597667, B = 4952256274, arrivals 183/110. -/
theorem cell10_arrivals :
    iter 183 4952256274 = 1 ∧ iter 110 44570306465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4952256274 ↔ P 44570306465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4952256274 ≠ iter k 44570306465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4198: u = 1187 + 4198*4096 = 17196195, B = 9905008402, arrivals 230/230. -/
theorem cell11_arrivals :
    iter 230 9905008402 = 1 ∧ iter 230 89145075617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9905008402 ↔ P 89145075617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 88243463. -/
theorem cell11_meet : iter 29 9905008402 = iter 29 89145075617 := by
  decide +kernel
/-- Cell 12 at j = 4198: u = 7331 + 4198*8192 = 34397347, B = 19812871954, arrivals 109/242. -/
theorem cell12_arrivals :
    iter 109 19812871954 = 1 ∧ iter 242 178315847585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19812871954 ↔ P 178315847585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19812871954 ≠ iter k 178315847585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4198: u = 3235 + 4198*16384 = 68783267, B = 39619161874, arrivals 175/175. -/
theorem cell13_arrivals :
    iter 175 39619161874 = 1 ∧ iter 175 356572456865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39619161874 ↔ P 356572456865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 43193. -/
theorem cell13_meet : iter 126 39619161874 = iter 126 356572456865 := by
  decide +kernel
/-- Cell 14 at j = 4198: u = 11427 + 4198*32768 = 137571491, B = 79241178898, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 79241178898 = 1 ∧ iter 176 713170610081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79241178898 ↔ P 713170610081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 172129475. -/
theorem cell14_meet : iter 77 79241178898 = iter 77 713170610081 := by
  decide +kernel
/-- Cell 16 at j = 4198: u = 27811 + 4198*131072 = 550268067, B = 316954406674, arrivals 235/178. -/
theorem cell16_arrivals :
    iter 235 316954406674 = 1 ∧ iter 178 2852589660065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316954406674 ↔ P 2852589660065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 316954406674 ≠ iter k 2852589660065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4198: u = 224419 + 4198*262144 = 1100704931, B = 634006040338, arrivals 114/152. -/
theorem cell17_arrivals :
    iter 114 634006040338 = 1 ∧ iter 152 5706054363041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634006040338 ↔ P 5706054363041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 151, value 2. -/
theorem cell17_meet : iter 151 634006040338 = iter 151 5706054363041 := by
  decide +kernel
/-- Cell 18 at j = 4198: u = 93347 + 4198*524288 = 2201054371, B = 1267807317778, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 1267807317778 = 1 ∧ iter 180 11410265860001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267807317778 ↔ P 11410265860001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 37226720. -/
theorem cell18_meet : iter 42 1267807317778 = iter 42 11410265860001 := by
  decide +kernel
/-- Cell 28 at j = 4198: u = 409824419 + 4198*452984832 = 1902040149155, B = 1095575125913362, arrivals 215/188. -/
theorem cell28_arrivals :
    iter 215 1095575125913362 = 1 ∧ iter 188 9860176133220257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095575125913362 ↔ P 9860176133220257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1095575125913362 ≠ iter k 9860176133220257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4198: [2, 3, 4, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19348498 ≠ iter k 174136481 ∧
    iter k 38695186 ≠ iter k 348256673 ∧
    iter k 77388562 ≠ iter k 696497057 ∧
    iter k 4952256274 ≠ iter k 44570306465 ∧
    iter k 19812871954 ≠ iter k 178315847585 ∧
    iter k 316954406674 ≠ iter k 2852589660065 ∧
    iter k 1095575125913362 ≠ iter k 9860176133220257 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4198
