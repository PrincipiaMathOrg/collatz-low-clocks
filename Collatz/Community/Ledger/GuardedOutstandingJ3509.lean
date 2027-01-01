set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3509.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3509, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3509 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3509.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3509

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










/-- Cell 0 at j = 3509: u = 0 + 3509*2 = 7018, B = 4042450, arrivals 84/149. -/
theorem cell0_arrivals :
    iter 84 4042450 = 1 ∧ iter 149 36382049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4042450 ↔ P 36382049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4042450 ≠ iter k 36382049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3509: u = 1 + 3509*4 = 14037, B = 8085394, arrivals 85/188. -/
theorem cell1_arrivals :
    iter 85 8085394 = 1 ∧ iter 188 72768545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8085394 ↔ P 72768545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8085394 ≠ iter k 72768545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3509: u = 7 + 3509*8 = 28079, B = 16173586, arrivals 189/146. -/
theorem cell2_arrivals :
    iter 189 16173586 = 1 ∧ iter 146 145562273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16173586 ↔ P 145562273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16173586 ≠ iter k 145562273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3509: u = 11 + 3509*16 = 56155, B = 32345362, arrivals 190/152. -/
theorem cell3_arrivals :
    iter 190 32345362 = 1 ∧ iter 152 291108257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32345362 ↔ P 291108257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 32345362 = iter 189 291108257 := by
  decide +kernel
/-- Cell 4 at j = 3509: u = 19 + 3509*32 = 112307, B = 64688914, arrivals 64/145. -/
theorem cell4_arrivals :
    iter 64 64688914 = 1 ∧ iter 145 582200225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64688914 ↔ P 582200225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64688914 ≠ iter k 582200225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3509: u = 3 + 3509*64 = 224579, B = 129357586, arrivals 211/154. -/
theorem cell5_arrivals :
    iter 211 129357586 = 1 ∧ iter 154 1164218273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129357586 ↔ P 1164218273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129357586 ≠ iter k 1164218273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3509: u = 99 + 3509*128 = 449251, B = 258768658, arrivals 166/147. -/
theorem cell6_arrivals :
    iter 166 258768658 = 1 ∧ iter 147 2328917921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258768658 ↔ P 2328917921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 258768658 ≠ iter k 2328917921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3509: u = 35 + 3509*256 = 898339, B = 517443346, arrivals 156/102. -/
theorem cell7_arrivals :
    iter 156 517443346 = 1 ∧ iter 102 4656990113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517443346 ↔ P 4656990113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 517443346 = iter 155 4656990113 := by
  decide +kernel
/-- Cell 8 at j = 3509: u = 419 + 3509*512 = 1797027, B = 1035087634, arrivals 157/130. -/
theorem cell8_arrivals :
    iter 157 1035087634 = 1 ∧ iter 130 9315788705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035087634 ↔ P 9315788705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1035087634 ≠ iter k 9315788705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3509: u = 675 + 3509*1024 = 3593891, B = 2070081298, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 2070081298 = 1 ∧ iter 196 18630731681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2070081298 ↔ P 18630731681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 65572625. -/
theorem cell9_meet : iter 24 2070081298 = iter 24 18630731681 := by
  decide +kernel
/-- Cell 10 at j = 3509: u = 163 + 3509*2048 = 7186595, B = 4139478802, arrivals 105/154. -/
theorem cell10_arrivals :
    iter 105 4139478802 = 1 ∧ iter 154 37255309217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4139478802 ↔ P 37255309217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4139478802 ≠ iter k 37255309217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3509: u = 1187 + 3509*4096 = 14374051, B = 8279453458, arrivals 225/225. -/
theorem cell11_arrivals :
    iter 225 8279453458 = 1 ∧ iter 225 74515081121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8279453458 ↔ P 74515081121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 147522872. -/
theorem cell11_meet : iter 28 8279453458 = iter 28 74515081121 := by
  decide +kernel
/-- Cell 12 at j = 3509: u = 7331 + 3509*8192 = 28753059, B = 16561762066, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 16561762066 = 1 ∧ iter 153 149055858593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16561762066 ↔ P 149055858593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 2336897. -/
theorem cell12_meet : iter 54 16561762066 = iter 54 149055858593 := by
  decide +kernel
/-- Cell 13 at j = 3509: u = 3235 + 3509*16384 = 57494691, B = 33116942098, arrivals 162/173. -/
theorem cell13_arrivals :
    iter 162 33116942098 = 1 ∧ iter 173 298052478881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33116942098 ↔ P 298052478881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33116942098 ≠ iter k 298052478881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3509: u = 11427 + 3509*32768 = 114994339, B = 66236739346, arrivals 201/163. -/
theorem cell14_arrivals :
    iter 201 66236739346 = 1 ∧ iter 163 596130654113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66236739346 ↔ P 596130654113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 66236739346 = iter 200 596130654113 := by
  decide +kernel
/-- Cell 16 at j = 3509: u = 27811 + 3509*131072 = 459959459, B = 264936648466, arrivals 100/111. -/
theorem cell16_arrivals :
    iter 100 264936648466 = 1 ∧ iter 111 2384429836193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264936648466 ↔ P 2384429836193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 264936648466 ≠ iter k 2384429836193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3509: u = 224419 + 3509*262144 = 920087715, B = 529970523922, arrivals 166/204. -/
theorem cell17_arrivals :
    iter 166 529970523922 = 1 ∧ iter 204 4769734715297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529970523922 ↔ P 4769734715297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 529970523922 = iter 203 4769734715297 := by
  decide +kernel
/-- Cell 18 at j = 3509: u = 93347 + 3509*524288 = 1839819939, B = 1059736284946, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 1059736284946 = 1 ∧ iter 205 9537626564513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059736284946 ↔ P 9537626564513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 470. -/
theorem cell18_meet : iter 123 1059736284946 = iter 123 9537626564513 := by
  decide +kernel
/-- Cell 28 at j = 3509: u = 409824419 + 3509*452984832 = 1589933599907, B = 915801753546514, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 915801753546514 = 1 ∧ iter 202 8242215781918625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915801753546514 ↔ P 8242215781918625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 252385481. -/
theorem cell28_meet : iter 63 915801753546514 = iter 63 8242215781918625 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3509: [0, 1, 2, 4, 5, 6, 8, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4042450 ≠ iter k 36382049 ∧
    iter k 8085394 ≠ iter k 72768545 ∧
    iter k 16173586 ≠ iter k 145562273 ∧
    iter k 64688914 ≠ iter k 582200225 ∧
    iter k 129357586 ≠ iter k 1164218273 ∧
    iter k 258768658 ≠ iter k 2328917921 ∧
    iter k 1035087634 ≠ iter k 9315788705 ∧
    iter k 4139478802 ≠ iter k 37255309217 ∧
    iter k 33116942098 ≠ iter k 298052478881 ∧
    iter k 264936648466 ≠ iter k 2384429836193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3509
