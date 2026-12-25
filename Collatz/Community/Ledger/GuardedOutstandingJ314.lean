set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 314.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 314, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 314 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 314.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ314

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










/-- Cell 0 at j = 314: u = 0 + 314*2 = 628, B = 361810, arrivals 117/79. -/
theorem cell0_arrivals :
    iter 117 361810 = 1 ∧ iter 79 3256289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361810 ↔ P 3256289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 361810 = iter 116 3256289 := by
  decide +kernel
/-- Cell 1 at j = 314: u = 1 + 314*4 = 1257, B = 724114, arrivals 80/137. -/
theorem cell1_arrivals :
    iter 80 724114 = 1 ∧ iter 137 6517025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724114 ↔ P 6517025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 724114 ≠ iter k 6517025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 314: u = 7 + 314*8 = 2519, B = 1451026, arrivals 65/119. -/
theorem cell2_arrivals :
    iter 65 1451026 = 1 ∧ iter 119 13059233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1451026 ↔ P 13059233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 1451026 = iter 118 13059233 := by
  decide +kernel
/-- Cell 3 at j = 314: u = 11 + 314*16 = 5035, B = 2900242, arrivals 82/177. -/
theorem cell3_arrivals :
    iter 82 2900242 = 1 ∧ iter 177 26102177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2900242 ↔ P 26102177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2900242 ≠ iter k 26102177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 314: u = 19 + 314*32 = 10067, B = 5798674, arrivals 83/75. -/
theorem cell4_arrivals :
    iter 83 5798674 = 1 ∧ iter 75 52188065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5798674 ↔ P 52188065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 2. -/
theorem cell4_meet : iter 82 5798674 = iter 82 52188065 := by
  decide +kernel
/-- Cell 5 at j = 314: u = 3 + 314*64 = 20099, B = 11577106, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 11577106 = 1 ∧ iter 122 104193953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11577106 ↔ P 104193953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 928262. -/
theorem cell5_meet : iter 29 11577106 = iter 29 104193953 := by
  decide +kernel
/-- Cell 6 at j = 314: u = 99 + 314*128 = 40291, B = 23207698, arrivals 199/88. -/
theorem cell6_arrivals :
    iter 199 23207698 = 1 ∧ iter 88 208869281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23207698 ↔ P 208869281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 23207698 ≠ iter k 208869281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 314: u = 35 + 314*256 = 80419, B = 46321426, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 46321426 = 1 ∧ iter 162 416892833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46321426 ↔ P 416892833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 928523. -/
theorem cell7_meet : iter 31 46321426 = iter 31 416892833 := by
  decide +kernel
/-- Cell 8 at j = 314: u = 419 + 314*512 = 161187, B = 92843794, arrivals 125/144. -/
theorem cell8_arrivals :
    iter 125 92843794 = 1 ∧ iter 144 835594145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92843794 ↔ P 835594145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 92843794 ≠ iter k 835594145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 314: u = 675 + 314*1024 = 322211, B = 185593618, arrivals 118/164. -/
theorem cell9_arrivals :
    iter 118 185593618 = 1 ∧ iter 164 1670342561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185593618 ↔ P 1670342561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 185593618 = iter 163 1670342561 := by
  decide +kernel
/-- Cell 10 at j = 314: u = 163 + 314*2048 = 643235, B = 370503442, arrivals 146/89. -/
theorem cell10_arrivals :
    iter 146 370503442 = 1 ∧ iter 89 3334530977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370503442 ↔ P 3334530977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 370503442 ≠ iter k 3334530977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 314: u = 1187 + 314*4096 = 1287331, B = 741502738, arrivals 177/166. -/
theorem cell11_arrivals :
    iter 177 741502738 = 1 ∧ iter 166 6673524641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741502738 ↔ P 6673524641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 741502738 ≠ iter k 6673524641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 314: u = 7331 + 314*8192 = 2579619, B = 1485860626, arrivals 129/156. -/
theorem cell12_arrivals :
    iter 129 1485860626 = 1 ∧ iter 156 13372745633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1485860626 ↔ P 13372745633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1485860626 ≠ iter k 13372745633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 314: u = 3235 + 314*16384 = 5147811, B = 2965139218, arrivals 187/233. -/
theorem cell13_arrivals :
    iter 187 2965139218 = 1 ∧ iter 233 26686252961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2965139218 ↔ P 26686252961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 2965139218 = iter 232 26686252961 := by
  decide +kernel
/-- Cell 14 at j = 314: u = 11427 + 314*32768 = 10300579, B = 5933133586, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 5933133586 = 1 ∧ iter 169 53398202273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5933133586 ↔ P 53398202273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 1567937. -/
theorem cell14_meet : iter 42 5933133586 = iter 42 53398202273 := by
  decide +kernel
/-- Cell 16 at j = 314: u = 27811 + 314*131072 = 41184419, B = 23722225426, arrivals 163/133. -/
theorem cell16_arrivals :
    iter 163 23722225426 = 1 ∧ iter 133 213500028833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23722225426 ↔ P 213500028833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 23722225426 = iter 162 213500028833 := by
  decide +kernel
/-- Cell 17 at j = 314: u = 224419 + 314*262144 = 82537635, B = 47541677842, arrivals 210/134. -/
theorem cell17_arrivals :
    iter 210 47541677842 = 1 ∧ iter 134 427875100577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47541677842 ↔ P 427875100577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 47541677842 = iter 209 427875100577 := by
  decide +kernel
/-- Cell 18 at j = 314: u = 93347 + 314*524288 = 164719779, B = 94878592786, arrivals 135/192. -/
theorem cell18_arrivals :
    iter 135 94878592786 = 1 ∧ iter 192 853907335073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94878592786 ↔ P 853907335073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 94878592786 ≠ iter k 853907335073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 314: u = 409824419 + 314*452984832 = 142647061667, B = 82164707520274, arrivals 205/251. -/
theorem cell28_arrivals :
    iter 205 82164707520274 = 1 ∧ iter 251 739482367682465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82164707520274 ↔ P 739482367682465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 82164707520274 = iter 250 739482367682465 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 314: [1, 3, 6, 8, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 724114 ≠ iter k 6517025 ∧
    iter k 2900242 ≠ iter k 26102177 ∧
    iter k 23207698 ≠ iter k 208869281 ∧
    iter k 92843794 ≠ iter k 835594145 ∧
    iter k 370503442 ≠ iter k 3334530977 ∧
    iter k 741502738 ≠ iter k 6673524641 ∧
    iter k 1485860626 ≠ iter k 13372745633 ∧
    iter k 94878592786 ≠ iter k 853907335073 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ314
