set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2554.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2554, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2554 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2554.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2554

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










/-- Cell 0 at j = 2554: u = 0 + 2554*2 = 5108, B = 2942290, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 2942290 = 1 ∧ iter 101 26480609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2942290 ↔ P 26480609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 55, value 151328. -/
theorem cell0_meet : iter 55 2942290 = iter 55 26480609 := by
  decide +kernel
/-- Cell 1 at j = 2554: u = 1 + 2554*4 = 10217, B = 5885074, arrivals 121/102. -/
theorem cell1_arrivals :
    iter 121 5885074 = 1 ∧ iter 102 52965665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5885074 ↔ P 52965665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5885074 ≠ iter k 52965665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2554: u = 7 + 2554*8 = 20439, B = 11772946, arrivals 68/122. -/
theorem cell2_arrivals :
    iter 68 11772946 = 1 ∧ iter 122 105956513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11772946 ↔ P 105956513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11772946 = iter 121 105956513 := by
  decide +kernel
/-- Cell 3 at j = 2554: u = 11 + 2554*16 = 40875, B = 23544082, arrivals 123/104. -/
theorem cell3_arrivals :
    iter 123 23544082 = 1 ∧ iter 104 211896737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23544082 ↔ P 211896737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23544082 ≠ iter k 211896737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2554: u = 19 + 2554*32 = 81747, B = 47086354, arrivals 105/132. -/
theorem cell4_arrivals :
    iter 105 47086354 = 1 ∧ iter 132 423777185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47086354 ↔ P 423777185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47086354 ≠ iter k 423777185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2554: u = 3 + 2554*64 = 163459, B = 94152466, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 94152466 = 1 ∧ iter 109 847372193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94152466 ↔ P 847372193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 4596527. -/
theorem cell5_meet : iter 63 94152466 = iter 63 847372193 := by
  decide +kernel
/-- Cell 6 at j = 2554: u = 99 + 2554*128 = 327011, B = 188358418, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 188358418 = 1 ∧ iter 134 1695225761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188358418 ↔ P 1695225761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 99, value 641. -/
theorem cell6_meet : iter 99 188358418 = iter 99 1695225761 := by
  decide +kernel
/-- Cell 7 at j = 2554: u = 35 + 2554*256 = 653859, B = 376622866, arrivals 146/135. -/
theorem cell7_arrivals :
    iter 146 376622866 = 1 ∧ iter 135 3389605793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376622866 ↔ P 3389605793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 376622866 ≠ iter k 3389605793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2554: u = 419 + 2554*512 = 1308067, B = 753446674, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 753446674 = 1 ∧ iter 109 6781020065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753446674 ↔ P 6781020065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 286397309. -/
theorem cell8_meet : iter 22 753446674 = iter 22 6781020065 := by
  decide +kernel
/-- Cell 9 at j = 2554: u = 675 + 2554*1024 = 2615971, B = 1506799378, arrivals 110/129. -/
theorem cell9_arrivals :
    iter 110 1506799378 = 1 ∧ iter 129 13561194401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1506799378 ↔ P 13561194401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1506799378 ≠ iter k 13561194401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2554: u = 163 + 2554*2048 = 5230755, B = 3012914962, arrivals 114/233. -/
theorem cell10_arrivals :
    iter 114 3012914962 = 1 ∧ iter 233 27116234657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3012914962 ↔ P 27116234657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3012914962 ≠ iter k 27116234657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2554: u = 1187 + 2554*4096 = 10462371, B = 6026325778, arrivals 139/131. -/
theorem cell11_arrivals :
    iter 139 6026325778 = 1 ∧ iter 131 54236932001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6026325778 ↔ P 54236932001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6026325778 = iter 138 54236932001 := by
  decide +kernel
/-- Cell 12 at j = 2554: u = 7331 + 2554*8192 = 20929699, B = 12055506706, arrivals 143/197. -/
theorem cell12_arrivals :
    iter 143 12055506706 = 1 ∧ iter 197 108499560353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12055506706 ↔ P 108499560353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 12055506706 = iter 196 108499560353 := by
  decide +kernel
/-- Cell 13 at j = 2554: u = 3235 + 2554*16384 = 41847971, B = 24104431378, arrivals 179/179. -/
theorem cell13_arrivals :
    iter 179 24104431378 = 1 ∧ iter 179 216939882401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24104431378 ↔ P 216939882401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 209. -/
theorem cell13_meet : iter 152 24104431378 = iter 152 216939882401 := by
  decide +kernel
/-- Cell 14 at j = 2554: u = 11427 + 2554*32768 = 83700899, B = 48211717906, arrivals 218/199. -/
theorem cell14_arrivals :
    iter 218 48211717906 = 1 ∧ iter 199 433905461153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48211717906 ↔ P 433905461153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48211717906 ≠ iter k 433905461153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2554: u = 27811 + 2554*131072 = 334785699, B = 192836562706, arrivals 144/182. -/
theorem cell16_arrivals :
    iter 144 192836562706 = 1 ∧ iter 182 1735529064353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192836562706 ↔ P 1735529064353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 192836562706 = iter 181 1735529064353 := by
  decide +kernel
/-- Cell 17 at j = 2554: u = 224419 + 2554*262144 = 669740195, B = 385770352402, arrivals 221/145. -/
theorem cell17_arrivals :
    iter 221 385770352402 = 1 ∧ iter 145 3471933171617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385770352402 ↔ P 3471933171617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 385770352402 = iter 220 3471933171617 := by
  decide +kernel
/-- Cell 18 at j = 2554: u = 93347 + 2554*524288 = 1339124899, B = 771335941906, arrivals 138/184. -/
theorem cell18_arrivals :
    iter 138 771335941906 = 1 ∧ iter 184 6942023477153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771335941906 ↔ P 6942023477153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 771335941906 = iter 183 6942023477153 := by
  decide +kernel
/-- Cell 28 at j = 2554: u = 409824419 + 2554*452984832 = 1157333085347, B = 666623857159954, arrivals 151/235. -/
theorem cell28_arrivals :
    iter 151 666623857159954 = 1 ∧ iter 235 5999614714439585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666623857159954 ↔ P 5999614714439585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 666623857159954 = iter 234 5999614714439585 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2554: [1, 3, 4, 7, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5885074 ≠ iter k 52965665 ∧
    iter k 23544082 ≠ iter k 211896737 ∧
    iter k 47086354 ≠ iter k 423777185 ∧
    iter k 376622866 ≠ iter k 3389605793 ∧
    iter k 1506799378 ≠ iter k 13561194401 ∧
    iter k 3012914962 ≠ iter k 27116234657 ∧
    iter k 48211717906 ≠ iter k 433905461153 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2554
