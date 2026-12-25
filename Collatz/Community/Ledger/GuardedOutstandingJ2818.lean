set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2818.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2818, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2818 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2818.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2818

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










/-- Cell 0 at j = 2818: u = 0 + 2818*2 = 5636, B = 3246418, arrivals 155/82. -/
theorem cell0_arrivals :
    iter 155 3246418 = 1 ∧ iter 82 29217761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3246418 ↔ P 29217761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3246418 ≠ iter k 29217761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2818: u = 1 + 2818*4 = 11273, B = 6493330, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6493330 = 1 ∧ iter 137 58439969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6493330 ↔ P 58439969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 20. -/
theorem cell1_meet : iter 131 6493330 = iter 131 58439969 := by
  decide +kernel
/-- Cell 2 at j = 2818: u = 7 + 2818*8 = 22551, B = 12989458, arrivals 81/138. -/
theorem cell2_arrivals :
    iter 81 12989458 = 1 ∧ iter 138 116905121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12989458 ↔ P 116905121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12989458 ≠ iter k 116905121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2818: u = 11 + 2818*16 = 45099, B = 25977106, arrivals 120/139. -/
theorem cell3_arrivals :
    iter 120 25977106 = 1 ∧ iter 139 233793953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25977106 ↔ P 233793953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25977106 ≠ iter k 233793953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2818: u = 19 + 2818*32 = 90195, B = 51952402, arrivals 140/121. -/
theorem cell4_arrivals :
    iter 140 51952402 = 1 ∧ iter 121 467571617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51952402 ↔ P 467571617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51952402 ≠ iter k 467571617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2818: u = 3 + 2818*64 = 180355, B = 103884562, arrivals 168/122. -/
theorem cell5_arrivals :
    iter 168 103884562 = 1 ∧ iter 122 934961057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103884562 ↔ P 934961057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 103884562 = iter 167 934961057 := by
  decide +kernel
/-- Cell 6 at j = 2818: u = 99 + 2818*128 = 360803, B = 207822610, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 207822610 = 1 ∧ iter 123 1870403489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207822610 ↔ P 1870403489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 17615. -/
theorem cell6_meet : iter 69 207822610 = iter 69 1870403489 := by
  decide +kernel
/-- Cell 7 at j = 2818: u = 35 + 2818*256 = 721443, B = 415551250, arrivals 138/143. -/
theorem cell7_arrivals :
    iter 138 415551250 = 1 ∧ iter 143 3739961249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415551250 ↔ P 3739961249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 415551250 ≠ iter k 3739961249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2818: u = 419 + 2818*512 = 1443235, B = 831303442, arrivals 171/239. -/
theorem cell8_arrivals :
    iter 171 831303442 = 1 ∧ iter 239 7481730977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831303442 ↔ P 7481730977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 238, value 2. -/
theorem cell8_meet : iter 238 831303442 = iter 238 7481730977 := by
  decide +kernel
/-- Cell 9 at j = 2818: u = 675 + 2818*1024 = 2886307, B = 1662512914, arrivals 140/172. -/
theorem cell9_arrivals :
    iter 140 1662512914 = 1 ∧ iter 172 14962616225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1662512914 ↔ P 14962616225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1662512914 = iter 171 14962616225 := by
  decide +kernel
/-- Cell 10 at j = 2818: u = 163 + 2818*2048 = 5771427, B = 3324342034, arrivals 89/249. -/
theorem cell10_arrivals :
    iter 89 3324342034 = 1 ∧ iter 249 29919078305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3324342034 ↔ P 29919078305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3324342034 = iter 248 29919078305 := by
  decide +kernel
/-- Cell 11 at j = 2818: u = 1187 + 2818*4096 = 11543715, B = 6649179922, arrivals 128/166. -/
theorem cell11_arrivals :
    iter 128 6649179922 = 1 ∧ iter 166 59842619297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6649179922 ↔ P 59842619297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 6649179922 = iter 165 59842619297 := by
  decide +kernel
/-- Cell 12 at j = 2818: u = 7331 + 2818*8192 = 23092387, B = 13301214994, arrivals 159/110. -/
theorem cell12_arrivals :
    iter 159 13301214994 = 1 ∧ iter 110 119710934945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13301214994 ↔ P 119710934945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13301214994 ≠ iter k 119710934945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2818: u = 3235 + 2818*16384 = 46173347, B = 26595847954, arrivals 111/130. -/
theorem cell13_arrivals :
    iter 111 26595847954 = 1 ∧ iter 130 239362631585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26595847954 ↔ P 239362631585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26595847954 ≠ iter k 239362631585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2818: u = 11427 + 2818*32768 = 92351651, B = 53194551058, arrivals 150/207. -/
theorem cell14_arrivals :
    iter 150 53194551058 = 1 ∧ iter 207 478750959521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53194551058 ↔ P 478750959521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53194551058 ≠ iter k 478750959521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2818: u = 27811 + 2818*131072 = 369388707, B = 212767895314, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 212767895314 = 1 ∧ iter 163 1914911057825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212767895314 ↔ P 1914911057825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 315923942. -/
theorem cell16_meet : iter 30 212767895314 = iter 30 1914911057825 := by
  decide +kernel
/-- Cell 17 at j = 2818: u = 224419 + 2818*262144 = 738946211, B = 425633017618, arrivals 164/180. -/
theorem cell17_arrivals :
    iter 164 425633017618 = 1 ∧ iter 180 3830697158561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425633017618 ↔ P 3830697158561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 425633017618 = iter 179 3830697158561 := by
  decide +kernel
/-- Cell 18 at j = 2818: u = 93347 + 2818*524288 = 1477536931, B = 851061272338, arrivals 257/238. -/
theorem cell18_arrivals :
    iter 257 851061272338 = 1 ∧ iter 238 7659551451041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851061272338 ↔ P 7659551451041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 851061272338 ≠ iter k 7659551451041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2818: u = 409824419 + 2818*452984832 = 1276921080995, B = 735506542653202, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 735506542653202 = 1 ∧ iter 254 6619558883878817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735506542653202 ↔ P 6619558883878817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 164000188775. -/
theorem cell28_meet : iter 47 735506542653202 = iter 47 6619558883878817 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2818: [0, 2, 3, 4, 7, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3246418 ≠ iter k 29217761 ∧
    iter k 12989458 ≠ iter k 116905121 ∧
    iter k 25977106 ≠ iter k 233793953 ∧
    iter k 51952402 ≠ iter k 467571617 ∧
    iter k 415551250 ≠ iter k 3739961249 ∧
    iter k 13301214994 ≠ iter k 119710934945 ∧
    iter k 26595847954 ≠ iter k 239362631585 ∧
    iter k 53194551058 ≠ iter k 478750959521 ∧
    iter k 851061272338 ≠ iter k 7659551451041 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2818
