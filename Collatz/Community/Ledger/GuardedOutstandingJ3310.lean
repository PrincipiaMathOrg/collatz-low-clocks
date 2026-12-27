set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3310.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3310, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3310 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3310.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3310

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










/-- Cell 0 at j = 3310: u = 0 + 3310*2 = 6620, B = 3813202, arrivals 71/160. -/
theorem cell0_arrivals :
    iter 71 3813202 = 1 ∧ iter 160 34318817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3813202 ↔ P 34318817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3813202 ≠ iter k 34318817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3310: u = 1 + 3310*4 = 13241, B = 7626898, arrivals 142/104. -/
theorem cell1_arrivals :
    iter 142 7626898 = 1 ∧ iter 104 68642081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7626898 ↔ P 68642081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7626898 = iter 141 68642081 := by
  decide +kernel
/-- Cell 2 at j = 3310: u = 7 + 3310*8 = 26487, B = 15256594, arrivals 143/162. -/
theorem cell2_arrivals :
    iter 143 15256594 = 1 ∧ iter 162 137309345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15256594 ↔ P 137309345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15256594 ≠ iter k 137309345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3310: u = 11 + 3310*16 = 52971, B = 30511378, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 30511378 = 1 ∧ iter 163 274602401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30511378 ↔ P 274602401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 389. -/
theorem cell3_meet : iter 86 30511378 = iter 86 274602401 := by
  decide +kernel
/-- Cell 4 at j = 3310: u = 19 + 3310*32 = 105939, B = 61020946, arrivals 107/91. -/
theorem cell4_arrivals :
    iter 107 61020946 = 1 ∧ iter 91 549188513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61020946 ↔ P 549188513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 61020946 = iter 106 549188513 := by
  decide +kernel
/-- Cell 5 at j = 3310: u = 3 + 3310*64 = 211843, B = 122021650, arrivals 165/146. -/
theorem cell5_arrivals :
    iter 165 122021650 = 1 ∧ iter 146 1098194849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122021650 ↔ P 1098194849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122021650 ≠ iter k 1098194849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3310: u = 99 + 3310*128 = 423779, B = 244096786, arrivals 204/166. -/
theorem cell6_arrivals :
    iter 204 244096786 = 1 ∧ iter 166 2196871073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244096786 ↔ P 2196871073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 244096786 = iter 203 2196871073 := by
  decide +kernel
/-- Cell 7 at j = 3310: u = 35 + 3310*256 = 847395, B = 488099602, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 488099602 = 1 ∧ iter 194 4392896417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488099602 ↔ P 4392896417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 724745. -/
theorem cell7_meet : iter 30 488099602 = iter 30 4392896417 := by
  decide +kernel
/-- Cell 8 at j = 3310: u = 419 + 3310*512 = 1695139, B = 976400146, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 976400146 = 1 ∧ iter 168 8787601313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976400146 ↔ P 8787601313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 109969049. -/
theorem cell8_meet : iter 19 976400146 = iter 19 8787601313 := by
  decide +kernel
/-- Cell 9 at j = 3310: u = 675 + 3310*1024 = 3390115, B = 1952706322, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 1952706322 = 1 ∧ iter 169 17574356897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1952706322 ↔ P 17574356897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 6966506. -/
theorem cell9_meet : iter 43 1952706322 = iter 43 17574356897 := by
  decide +kernel
/-- Cell 10 at j = 3310: u = 163 + 3310*2048 = 6779043, B = 3904728850, arrivals 170/132. -/
theorem cell10_arrivals :
    iter 170 3904728850 = 1 ∧ iter 132 35142559649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3904728850 ↔ P 35142559649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3904728850 = iter 169 35142559649 := by
  decide +kernel
/-- Cell 11 at j = 3310: u = 1187 + 3310*4096 = 13558947, B = 7809953554, arrivals 228/114. -/
theorem cell11_arrivals :
    iter 228 7809953554 = 1 ∧ iter 114 70289581985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7809953554 ↔ P 70289581985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 7809953554 = iter 227 70289581985 := by
  decide +kernel
/-- Cell 12 at j = 3310: u = 7331 + 3310*8192 = 27122851, B = 15622762258, arrivals 153/172. -/
theorem cell12_arrivals :
    iter 153 15622762258 = 1 ∧ iter 172 140604860321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15622762258 ↔ P 140604860321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15622762258 ≠ iter k 140604860321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3310: u = 3235 + 3310*16384 = 54234275, B = 31238942482, arrivals 265/200. -/
theorem cell13_arrivals :
    iter 265 31238942482 = 1 ∧ iter 200 281150482337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31238942482 ↔ P 281150482337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31238942482 ≠ iter k 281150482337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3310: u = 11427 + 3310*32768 = 108473507, B = 62480740114, arrivals 174/239. -/
theorem cell14_arrivals :
    iter 174 62480740114 = 1 ∧ iter 239 562326661025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62480740114 ↔ P 562326661025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62480740114 ≠ iter k 562326661025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3310: u = 27811 + 3310*131072 = 433876131, B = 249912651538, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 249912651538 = 1 ∧ iter 157 2249213863841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249912651538 ↔ P 2249213863841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 594394490. -/
theorem cell16_meet : iter 42 249912651538 = iter 42 2249213863841 := by
  decide +kernel
/-- Cell 17 at j = 3310: u = 224419 + 3310*262144 = 867921059, B = 499922530066, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 499922530066 = 1 ∧ iter 158 4499302770593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499922530066 ↔ P 4499302770593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 6362948. -/
theorem cell17_meet : iter 86 499922530066 = iter 86 4499302770593 := by
  decide +kernel
/-- Cell 18 at j = 3310: u = 93347 + 3310*524288 = 1735486627, B = 999640297234, arrivals 159/159. -/
theorem cell18_arrivals :
    iter 159 999640297234 = 1 ∧ iter 159 8996762675105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999640297234 ↔ P 8996762675105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 200. -/
theorem cell18_meet : iter 140 999640297234 = iter 140 8996762675105 := by
  decide +kernel
/-- Cell 28 at j = 3310: u = 409824419 + 3310*452984832 = 1499789618339, B = 863878820163346, arrivals 248/221. -/
theorem cell28_arrivals :
    iter 248 863878820163346 = 1 ∧ iter 221 7774909381470113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863878820163346 ↔ P 7774909381470113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 863878820163346 ≠ iter k 7774909381470113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3310: [0, 2, 5, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3813202 ≠ iter k 34318817 ∧
    iter k 15256594 ≠ iter k 137309345 ∧
    iter k 122021650 ≠ iter k 1098194849 ∧
    iter k 15622762258 ≠ iter k 140604860321 ∧
    iter k 31238942482 ≠ iter k 281150482337 ∧
    iter k 62480740114 ≠ iter k 562326661025 ∧
    iter k 863878820163346 ≠ iter k 7774909381470113 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3310
