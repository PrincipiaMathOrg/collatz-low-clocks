set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3308.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3308, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3308 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3308.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3308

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










/-- Cell 0 at j = 3308: u = 0 + 3308*2 = 6616, B = 3810898, arrivals 141/152. -/
theorem cell0_arrivals :
    iter 141 3810898 = 1 ∧ iter 152 34298081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3810898 ↔ P 34298081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3810898 ≠ iter k 34298081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3308: u = 1 + 3308*4 = 13233, B = 7622290, arrivals 123/153. -/
theorem cell1_arrivals :
    iter 123 7622290 = 1 ∧ iter 153 68600609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7622290 ↔ P 68600609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7622290 = iter 152 68600609 := by
  decide +kernel
/-- Cell 2 at j = 3308: u = 7 + 3308*8 = 26471, B = 15247378, arrivals 105/170. -/
theorem cell2_arrivals :
    iter 105 15247378 = 1 ∧ iter 170 137226401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15247378 ↔ P 137226401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15247378 ≠ iter k 137226401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3308: u = 11 + 3308*16 = 52939, B = 30492946, arrivals 106/144. -/
theorem cell3_arrivals :
    iter 106 30492946 = 1 ∧ iter 144 274436513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30492946 ↔ P 274436513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 30492946 = iter 143 274436513 := by
  decide +kernel
/-- Cell 4 at j = 3308: u = 19 + 3308*32 = 105875, B = 60984082, arrivals 172/126. -/
theorem cell4_arrivals :
    iter 172 60984082 = 1 ∧ iter 126 548856737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60984082 ↔ P 548856737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 60984082 = iter 171 548856737 := by
  decide +kernel
/-- Cell 5 at j = 3308: u = 3 + 3308*64 = 211715, B = 121947922, arrivals 108/119. -/
theorem cell5_arrivals :
    iter 108 121947922 = 1 ∧ iter 119 1097531297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121947922 ↔ P 1097531297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121947922 ≠ iter k 1097531297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3308: u = 99 + 3308*128 = 423523, B = 243949330, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 243949330 = 1 ∧ iter 109 2195543969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243949330 ↔ P 2195543969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 30909701. -/
theorem cell6_meet : iter 22 243949330 = iter 22 2195543969 := by
  decide +kernel
/-- Cell 7 at j = 3308: u = 35 + 3308*256 = 846883, B = 487804690, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 487804690 = 1 ∧ iter 148 4390242209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487804690 ↔ P 4390242209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48835550. -/
theorem cell7_meet : iter 16 487804690 = iter 16 4390242209 := by
  decide +kernel
/-- Cell 8 at j = 3308: u = 419 + 3308*512 = 1694115, B = 975810322, arrivals 111/187. -/
theorem cell8_arrivals :
    iter 111 975810322 = 1 ∧ iter 187 8782292897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975810322 ↔ P 8782292897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 975810322 = iter 186 8782292897 := by
  decide +kernel
/-- Cell 9 at j = 3308: u = 675 + 3308*1024 = 3388067, B = 1951526674, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1951526674 = 1 ∧ iter 112 17563740065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1951526674 ↔ P 17563740065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 6962294. -/
theorem cell9_meet : iter 43 1951526674 = iter 43 17563740065 := by
  decide +kernel
/-- Cell 10 at j = 3308: u = 163 + 3308*2048 = 6774947, B = 3902369554, arrivals 170/208. -/
theorem cell10_arrivals :
    iter 170 3902369554 = 1 ∧ iter 208 35121325985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3902369554 ↔ P 35121325985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3902369554 = iter 207 35121325985 := by
  decide +kernel
/-- Cell 11 at j = 3308: u = 1187 + 3308*4096 = 13550755, B = 7805234962, arrivals 171/152. -/
theorem cell11_arrivals :
    iter 171 7805234962 = 1 ∧ iter 152 70247114657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7805234962 ↔ P 70247114657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7805234962 ≠ iter k 70247114657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3308: u = 7331 + 3308*8192 = 27106467, B = 15613325074, arrivals 134/183. -/
theorem cell12_arrivals :
    iter 134 15613325074 = 1 ∧ iter 183 140519925665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15613325074 ↔ P 140519925665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15613325074 ≠ iter k 140519925665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3308: u = 3235 + 3308*16384 = 54201507, B = 31220068114, arrivals 100/257. -/
theorem cell13_arrivals :
    iter 100 31220068114 = 1 ∧ iter 257 280980613025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31220068114 ↔ P 280980613025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31220068114 ≠ iter k 280980613025 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3308: u = 11427 + 3308*32768 = 108407971, B = 62442991378, arrivals 136/212. -/
theorem cell14_arrivals :
    iter 136 62442991378 = 1 ∧ iter 212 561986922401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62442991378 ↔ P 561986922401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 62442991378 = iter 211 561986922401 := by
  decide +kernel
/-- Cell 16 at j = 3308: u = 27811 + 3308*131072 = 433613987, B = 249761656594, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 249761656594 = 1 ∧ iter 168 2247854909345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249761656594 ↔ P 2247854909345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 418628. -/
theorem cell16_meet : iter 81 249761656594 = iter 81 2247854909345 := by
  decide +kernel
/-- Cell 17 at j = 3308: u = 224419 + 3308*262144 = 867396771, B = 499620540178, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 499620540178 = 1 ∧ iter 204 4496584861601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499620540178 ↔ P 4496584861601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 499620540178 = iter 203 4496584861601 := by
  decide +kernel
/-- Cell 18 at j = 3308: u = 93347 + 3308*524288 = 1734438051, B = 999036317458, arrivals 121/178. -/
theorem cell18_arrivals :
    iter 121 999036317458 = 1 ∧ iter 178 8991326857121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999036317458 ↔ P 8991326857121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 999036317458 ≠ iter k 8991326857121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3308: u = 409824419 + 3308*452984832 = 1498883648675, B = 863356981636882, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 863356981636882 = 1 ∧ iter 210 7770212834731937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863356981636882 ↔ P 7770212834731937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 89, value 50873573. -/
theorem cell28_meet : iter 89 863356981636882 = iter 89 7770212834731937 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3308: [0, 2, 5, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3810898 ≠ iter k 34298081 ∧
    iter k 15247378 ≠ iter k 137226401 ∧
    iter k 121947922 ≠ iter k 1097531297 ∧
    iter k 7805234962 ≠ iter k 70247114657 ∧
    iter k 15613325074 ≠ iter k 140519925665 ∧
    iter k 31220068114 ≠ iter k 280980613025 ∧
    iter k 999036317458 ≠ iter k 8991326857121 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3308
