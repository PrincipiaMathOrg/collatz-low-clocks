set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3750.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3750, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3750 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3750.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3750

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










/-- Cell 0 at j = 3750: u = 0 + 3750*2 = 7500, B = 4320082, arrivals 130/133. -/
theorem cell0_arrivals :
    iter 130 4320082 = 1 ∧ iter 133 38880737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4320082 ↔ P 38880737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4320082 ≠ iter k 38880737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3750: u = 1 + 3750*4 = 15001, B = 8640658, arrivals 223/66. -/
theorem cell1_arrivals :
    iter 223 8640658 = 1 ∧ iter 66 77765921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8640658 ↔ P 77765921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8640658 ≠ iter k 77765921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3750: u = 7 + 3750*8 = 30007, B = 17284114, arrivals 67/224. -/
theorem cell2_arrivals :
    iter 67 17284114 = 1 ∧ iter 224 155557025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17284114 ↔ P 155557025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17284114 ≠ iter k 155557025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3750: u = 11 + 3750*16 = 60011, B = 34566418, arrivals 160/133. -/
theorem cell3_arrivals :
    iter 160 34566418 = 1 ∧ iter 133 311097761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34566418 ↔ P 311097761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34566418 ≠ iter k 311097761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3750: u = 19 + 3750*32 = 120019, B = 69131026, arrivals 137/161. -/
theorem cell4_arrivals :
    iter 137 69131026 = 1 ∧ iter 161 622179233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69131026 ↔ P 622179233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 69131026 = iter 160 622179233 := by
  decide +kernel
/-- Cell 5 at j = 3750: u = 3 + 3750*64 = 240003, B = 138241810, arrivals 135/86. -/
theorem cell5_arrivals :
    iter 135 138241810 = 1 ∧ iter 86 1244176289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138241810 ↔ P 1244176289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138241810 ≠ iter k 1244176289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3750: u = 99 + 3750*128 = 480099, B = 276537106, arrivals 163/98. -/
theorem cell6_arrivals :
    iter 163 276537106 = 1 ∧ iter 98 2488833953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276537106 ↔ P 2488833953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 276537106 ≠ iter k 2488833953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3750: u = 35 + 3750*256 = 960035, B = 552980242, arrivals 137/229. -/
theorem cell7_arrivals :
    iter 137 552980242 = 1 ∧ iter 229 4976822177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552980242 ↔ P 4976822177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 228, value 2. -/
theorem cell7_meet : iter 228 552980242 = iter 228 4976822177 := by
  decide +kernel
/-- Cell 8 at j = 3750: u = 419 + 3750*512 = 1920419, B = 1106161426, arrivals 165/89. -/
theorem cell8_arrivals :
    iter 165 1106161426 = 1 ∧ iter 89 9955452833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106161426 ↔ P 9955452833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1106161426 = iter 164 9955452833 := by
  decide +kernel
/-- Cell 9 at j = 3750: u = 675 + 3750*1024 = 3840675, B = 2212228882, arrivals 231/142. -/
theorem cell9_arrivals :
    iter 231 2212228882 = 1 ∧ iter 142 19910059937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2212228882 ↔ P 19910059937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2212228882 ≠ iter k 19910059937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3750: u = 163 + 3750*2048 = 7680163, B = 4423773970, arrivals 186/159. -/
theorem cell10_arrivals :
    iter 186 4423773970 = 1 ∧ iter 159 39813965729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4423773970 ↔ P 39813965729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4423773970 ≠ iter k 39813965729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3750: u = 1187 + 3750*4096 = 15361187, B = 8848043794, arrivals 168/144. -/
theorem cell11_arrivals :
    iter 168 8848043794 = 1 ∧ iter 144 79632394145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8848043794 ↔ P 79632394145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8848043794 = iter 167 79632394145 := by
  decide +kernel
/-- Cell 12 at j = 3750: u = 7331 + 3750*8192 = 30727331, B = 17698942738, arrivals 61/234. -/
theorem cell12_arrivals :
    iter 61 17698942738 = 1 ∧ iter 234 159290484641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17698942738 ↔ P 159290484641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17698942738 ≠ iter k 159290484641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3750: u = 3235 + 3750*16384 = 61443235, B = 35391303442, arrivals 146/292. -/
theorem cell13_arrivals :
    iter 146 35391303442 = 1 ∧ iter 292 318521730977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35391303442 ↔ P 318521730977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 291, value 2. -/
theorem cell13_meet : iter 291 35391303442 = iter 291 318521730977 := by
  decide +kernel
/-- Cell 14 at j = 3750: u = 11427 + 3750*32768 = 122891427, B = 70785462034, arrivals 152/263. -/
theorem cell14_arrivals :
    iter 152 70785462034 = 1 ∧ iter 263 637069158305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70785462034 ↔ P 637069158305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70785462034 ≠ iter k 637069158305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3750: u = 27811 + 3750*131072 = 491547811, B = 283131539218, arrivals 192/100. -/
theorem cell16_arrivals :
    iter 192 283131539218 = 1 ∧ iter 100 2548183852961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283131539218 ↔ P 2548183852961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 283131539218 = iter 191 2548183852961 := by
  decide +kernel
/-- Cell 17 at j = 3750: u = 224419 + 3750*262144 = 983264419, B = 566360305426, arrivals 174/258. -/
theorem cell17_arrivals :
    iter 174 566360305426 = 1 ∧ iter 258 5097242748833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566360305426 ↔ P 5097242748833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 566360305426 = iter 257 5097242748833 := by
  decide +kernel
/-- Cell 18 at j = 3750: u = 93347 + 3750*524288 = 1966173347, B = 1132515847954, arrivals 148/175. -/
theorem cell18_arrivals :
    iter 148 1132515847954 = 1 ∧ iter 175 10192642631585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132515847954 ↔ P 10192642631585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1132515847954 ≠ iter k 10192642631585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3750: u = 409824419 + 3750*452984832 = 1699102944419, B = 978683295985426, arrivals 226/329. -/
theorem cell28_arrivals :
    iter 226 978683295985426 = 1 ∧ iter 329 8808149663868833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978683295985426 ↔ P 8808149663868833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 978683295985426 ≠ iter k 8808149663868833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 3750: [0, 1, 2, 3, 5, 6, 9, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4320082 ≠ iter k 38880737 ∧
    iter k 8640658 ≠ iter k 77765921 ∧
    iter k 17284114 ≠ iter k 155557025 ∧
    iter k 34566418 ≠ iter k 311097761 ∧
    iter k 138241810 ≠ iter k 1244176289 ∧
    iter k 276537106 ≠ iter k 2488833953 ∧
    iter k 2212228882 ≠ iter k 19910059937 ∧
    iter k 4423773970 ≠ iter k 39813965729 ∧
    iter k 17698942738 ≠ iter k 159290484641 ∧
    iter k 70785462034 ≠ iter k 637069158305 ∧
    iter k 1132515847954 ≠ iter k 10192642631585 ∧
    iter k 978683295985426 ≠ iter k 8808149663868833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3750
