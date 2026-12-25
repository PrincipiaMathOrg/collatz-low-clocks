set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2656.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2656, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2656 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2656.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2656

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










/-- Cell 0 at j = 2656: u = 0 + 2656*2 = 5312, B = 3059794, arrivals 101/128. -/
theorem cell0_arrivals :
    iter 101 3059794 = 1 ∧ iter 128 27538145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3059794 ↔ P 27538145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3059794 ≠ iter k 27538145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2656: u = 1 + 2656*4 = 10625, B = 6120082, arrivals 94/129. -/
theorem cell1_arrivals :
    iter 94 6120082 = 1 ∧ iter 129 55080737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6120082 ↔ P 55080737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6120082 ≠ iter k 55080737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2656: u = 7 + 2656*8 = 21255, B = 12242962, arrivals 130/157. -/
theorem cell2_arrivals :
    iter 130 12242962 = 1 ∧ iter 157 110186657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12242962 ↔ P 110186657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12242962 ≠ iter k 110186657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2656: u = 11 + 2656*16 = 42507, B = 24484114, arrivals 150/131. -/
theorem cell3_arrivals :
    iter 150 24484114 = 1 ∧ iter 131 220357025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24484114 ↔ P 220357025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24484114 ≠ iter k 220357025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2656: u = 19 + 2656*32 = 85011, B = 48966418, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 48966418 = 1 ∧ iter 97 440697761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48966418 ↔ P 440697761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 9433442. -/
theorem cell4_meet : iter 42 48966418 = iter 42 440697761 := by
  decide +kernel
/-- Cell 5 at j = 2656: u = 3 + 2656*64 = 169987, B = 97912594, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 97912594 = 1 ∧ iter 133 881213345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97912594 ↔ P 881213345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 16541408. -/
theorem cell5_meet : iter 20 97912594 = iter 20 881213345 := by
  decide +kernel
/-- Cell 6 at j = 2656: u = 99 + 2656*128 = 340067, B = 195878674, arrivals 161/134. -/
theorem cell6_arrivals :
    iter 161 195878674 = 1 ∧ iter 134 1762908065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195878674 ↔ P 1762908065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 195878674 ≠ iter k 1762908065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2656: u = 35 + 2656*256 = 679971, B = 391663378, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 391663378 = 1 ∧ iter 81 3524970401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391663378 ↔ P 3524970401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39210563. -/
theorem cell7_meet : iter 16 391663378 = iter 16 3524970401 := by
  decide +kernel
/-- Cell 8 at j = 2656: u = 419 + 2656*512 = 1360291, B = 783527698, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 783527698 = 1 ∧ iter 193 7051749281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783527698 ↔ P 7051749281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 58830932. -/
theorem cell8_meet : iter 18 783527698 = iter 18 7051749281 := by
  decide +kernel
/-- Cell 9 at j = 2656: u = 675 + 2656*1024 = 2720419, B = 1566961426, arrivals 164/221. -/
theorem cell9_arrivals :
    iter 164 1566961426 = 1 ∧ iter 221 14102652833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1566961426 ↔ P 14102652833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1566961426 ≠ iter k 14102652833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2656: u = 163 + 2656*2048 = 5439651, B = 3133239058, arrivals 111/222. -/
theorem cell10_arrivals :
    iter 111 3133239058 = 1 ∧ iter 222 28199151521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3133239058 ↔ P 28199151521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3133239058 ≠ iter k 28199151521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2656: u = 1187 + 2656*4096 = 10880163, B = 6266973970, arrivals 139/177. -/
theorem cell11_arrivals :
    iter 139 6266973970 = 1 ∧ iter 177 56402765729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6266973970 ↔ P 56402765729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6266973970 = iter 176 56402765729 := by
  decide +kernel
/-- Cell 12 at j = 2656: u = 7331 + 2656*8192 = 21765283, B = 12536803090, arrivals 102/224. -/
theorem cell12_arrivals :
    iter 102 12536803090 = 1 ∧ iter 224 112831227809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12536803090 ↔ P 112831227809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12536803090 = iter 223 112831227809 := by
  decide +kernel
/-- Cell 13 at j = 2656: u = 3235 + 2656*16384 = 43519139, B = 25067024146, arrivals 141/168. -/
theorem cell13_arrivals :
    iter 141 25067024146 = 1 ∧ iter 168 225603217313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25067024146 ↔ P 225603217313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25067024146 ≠ iter k 225603217313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2656: u = 11427 + 2656*32768 = 87043235, B = 50136903442, arrivals 142/161. -/
theorem cell14_arrivals :
    iter 142 50136903442 = 1 ∧ iter 161 451232130977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50136903442 ↔ P 451232130977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50136903442 ≠ iter k 451232130977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2656: u = 27811 + 2656*131072 = 348155043, B = 200537304850, arrivals 171/144. -/
theorem cell16_arrivals :
    iter 171 200537304850 = 1 ∧ iter 144 1804835743649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200537304850 ↔ P 1804835743649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200537304850 ≠ iter k 1804835743649 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2656: u = 224419 + 2656*262144 = 696478883, B = 401171836690, arrivals 107/164. -/
theorem cell17_arrivals :
    iter 107 401171836690 = 1 ∧ iter 164 3610546530209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401171836690 ↔ P 3610546530209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 401171836690 ≠ iter k 3610546530209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2656: u = 93347 + 2656*524288 = 1392602275, B = 802138910482, arrivals 146/92. -/
theorem cell18_arrivals :
    iter 146 802138910482 = 1 ∧ iter 92 7219250194337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802138910482 ↔ P 7219250194337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 802138910482 = iter 145 7219250194337 := by
  decide +kernel
/-- Cell 28 at j = 2656: u = 409824419 + 2656*452984832 = 1203537538211, B = 693237622009618, arrivals 178/116. -/
theorem cell28_arrivals :
    iter 178 693237622009618 = 1 ∧ iter 116 6239138598086561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693237622009618 ↔ P 6239138598086561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 177, value 2. -/
theorem cell28_meet : iter 177 693237622009618 = iter 177 6239138598086561 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2656: [0, 1, 2, 3, 6, 9, 10, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3059794 ≠ iter k 27538145 ∧
    iter k 6120082 ≠ iter k 55080737 ∧
    iter k 12242962 ≠ iter k 110186657 ∧
    iter k 24484114 ≠ iter k 220357025 ∧
    iter k 195878674 ≠ iter k 1762908065 ∧
    iter k 1566961426 ≠ iter k 14102652833 ∧
    iter k 3133239058 ≠ iter k 28199151521 ∧
    iter k 25067024146 ≠ iter k 225603217313 ∧
    iter k 50136903442 ≠ iter k 451232130977 ∧
    iter k 200537304850 ≠ iter k 1804835743649 ∧
    iter k 401171836690 ≠ iter k 3610546530209 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2656
