set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 325.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 325, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 325 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 325.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ325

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










/-- Cell 0 at j = 325: u = 0 + 325*2 = 650, B = 374482, arrivals 117/52. -/
theorem cell0_arrivals :
    iter 117 374482 = 1 ∧ iter 52 3370337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374482 ↔ P 3370337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 374482 ≠ iter k 3370337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 325: u = 1 + 325*4 = 1301, B = 749458, arrivals 91/137. -/
theorem cell1_arrivals :
    iter 91 749458 = 1 ∧ iter 137 6745121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749458 ↔ P 6745121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 749458 = iter 136 6745121 := by
  decide +kernel
/-- Cell 2 at j = 325: u = 7 + 325*8 = 2607, B = 1501714, arrivals 62/127. -/
theorem cell2_arrivals :
    iter 62 1501714 = 1 ∧ iter 127 13515425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1501714 ↔ P 13515425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1501714 ≠ iter k 13515425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 325: u = 11 + 325*16 = 5211, B = 3001618, arrivals 131/193. -/
theorem cell3_arrivals :
    iter 131 3001618 = 1 ∧ iter 193 27014561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3001618 ↔ P 27014561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 192, value 2. -/
theorem cell3_meet : iter 192 3001618 = iter 192 27014561 := by
  decide +kernel
/-- Cell 4 at j = 325: u = 19 + 325*32 = 10419, B = 6001426, arrivals 83/178. -/
theorem cell4_arrivals :
    iter 83 6001426 = 1 ∧ iter 178 54012833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6001426 ↔ P 54012833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6001426 ≠ iter k 54012833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 325: u = 3 + 325*64 = 20803, B = 11982610, arrivals 130/187. -/
theorem cell5_arrivals :
    iter 130 11982610 = 1 ∧ iter 187 107843489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11982610 ↔ P 107843489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11982610 ≠ iter k 107843489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 325: u = 99 + 325*128 = 41699, B = 24018706, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 24018706 = 1 ∧ iter 112 216168353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24018706 ↔ P 216168353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 3851678. -/
theorem cell6_meet : iter 28 24018706 = iter 28 216168353 := by
  decide +kernel
/-- Cell 7 at j = 325: u = 35 + 325*256 = 83235, B = 47943442, arrivals 143/189. -/
theorem cell7_arrivals :
    iter 143 47943442 = 1 ∧ iter 189 431490977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47943442 ↔ P 431490977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 47943442 = iter 188 431490977 := by
  decide +kernel
/-- Cell 8 at j = 325: u = 419 + 325*512 = 166819, B = 96087826, arrivals 71/190. -/
theorem cell8_arrivals :
    iter 71 96087826 = 1 ∧ iter 190 864790433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96087826 ↔ P 864790433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 96087826 ≠ iter k 864790433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 325: u = 675 + 325*1024 = 333475, B = 192081682, arrivals 137/145. -/
theorem cell9_arrivals :
    iter 137 192081682 = 1 ∧ iter 145 1728735137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192081682 ↔ P 1728735137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 192081682 = iter 144 1728735137 := by
  decide +kernel
/-- Cell 10 at j = 325: u = 163 + 325*2048 = 665763, B = 383479570, arrivals 84/116. -/
theorem cell10_arrivals :
    iter 84 383479570 = 1 ∧ iter 116 3451316129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383479570 ↔ P 3451316129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 383479570 = iter 115 3451316129 := by
  decide +kernel
/-- Cell 11 at j = 325: u = 1187 + 325*4096 = 1332387, B = 767454994, arrivals 223/101. -/
theorem cell11_arrivals :
    iter 223 767454994 = 1 ∧ iter 101 6907094945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767454994 ↔ P 6907094945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 767454994 = iter 222 6907094945 := by
  decide +kernel
/-- Cell 12 at j = 325: u = 7331 + 325*8192 = 2669731, B = 1537765138, arrivals 175/186. -/
theorem cell12_arrivals :
    iter 175 1537765138 = 1 ∧ iter 186 13839886241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1537765138 ↔ P 13839886241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1537765138 ≠ iter k 13839886241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 325: u = 3235 + 325*16384 = 5328035, B = 3068948242, arrivals 130/222. -/
theorem cell13_arrivals :
    iter 130 3068948242 = 1 ∧ iter 222 27620534177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3068948242 ↔ P 27620534177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 3068948242 = iter 221 27620534177 := by
  decide +kernel
/-- Cell 14 at j = 325: u = 11427 + 325*32768 = 10661027, B = 6140751634, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 6140751634 = 1 ∧ iter 104 55266764705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6140751634 ↔ P 55266764705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 65063. -/
theorem cell14_meet : iter 72 6140751634 = iter 72 55266764705 := by
  decide +kernel
/-- Cell 16 at j = 325: u = 27811 + 325*131072 = 42626211, B = 24552697618, arrivals 179/141. -/
theorem cell16_arrivals :
    iter 179 24552697618 = 1 ∧ iter 141 220974278561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24552697618 ↔ P 220974278561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 24552697618 = iter 178 220974278561 := by
  decide +kernel
/-- Cell 17 at j = 325: u = 224419 + 325*262144 = 85421219, B = 49202622226, arrivals 180/175. -/
theorem cell17_arrivals :
    iter 180 49202622226 = 1 ∧ iter 175 442823600033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49202622226 ↔ P 442823600033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 49202622226 ≠ iter k 442823600033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 325: u = 93347 + 325*524288 = 170486947, B = 98200481554, arrivals 265/176. -/
theorem cell18_arrivals :
    iter 265 98200481554 = 1 ∧ iter 176 883804333985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98200481554 ↔ P 883804333985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 98200481554 ≠ iter k 883804333985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 325: u = 409824419 + 325*452984832 = 147629894819, B = 85034819415826, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 85034819415826 = 1 ∧ iter 197 765313374742433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85034819415826 ↔ P 765313374742433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 5713949. -/
theorem cell28_meet : iter 111 85034819415826 = iter 111 765313374742433 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 325: [0, 2, 4, 5, 8, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 374482 ≠ iter k 3370337 ∧
    iter k 1501714 ≠ iter k 13515425 ∧
    iter k 6001426 ≠ iter k 54012833 ∧
    iter k 11982610 ≠ iter k 107843489 ∧
    iter k 96087826 ≠ iter k 864790433 ∧
    iter k 1537765138 ≠ iter k 13839886241 ∧
    iter k 49202622226 ≠ iter k 442823600033 ∧
    iter k 98200481554 ≠ iter k 883804333985 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ325
