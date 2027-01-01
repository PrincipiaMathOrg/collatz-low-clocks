set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3623.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3623, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3623 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3623.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3623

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










/-- Cell 0 at j = 3623: u = 0 + 3623*2 = 7246, B = 4173778, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4173778 = 1 ∧ iter 92 37564001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4173778 ↔ P 37564001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 334658. -/
theorem cell0_meet : iter 29 4173778 = iter 29 37564001 := by
  decide +kernel
/-- Cell 1 at j = 3623: u = 1 + 3623*4 = 14493, B = 8348050, arrivals 131/112. -/
theorem cell1_arrivals :
    iter 131 8348050 = 1 ∧ iter 112 75132449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8348050 ↔ P 75132449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8348050 ≠ iter k 75132449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3623: u = 7 + 3623*8 = 28991, B = 16698898, arrivals 124/124. -/
theorem cell2_arrivals :
    iter 124 16698898 = 1 ∧ iter 124 150290081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16698898 ↔ P 150290081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 753149. -/
theorem cell2_meet : iter 33 16698898 = iter 33 150290081 := by
  decide +kernel
/-- Cell 3 at j = 3623: u = 11 + 3623*16 = 57979, B = 33395986, arrivals 95/152. -/
theorem cell3_arrivals :
    iter 95 33395986 = 1 ∧ iter 152 300563873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33395986 ↔ P 300563873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33395986 ≠ iter k 300563873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3623: u = 19 + 3623*32 = 115955, B = 66790162, arrivals 153/142. -/
theorem cell4_arrivals :
    iter 153 66790162 = 1 ∧ iter 142 601111457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66790162 ↔ P 601111457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66790162 ≠ iter k 601111457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3623: u = 3 + 3623*64 = 231875, B = 133560082, arrivals 97/135. -/
theorem cell5_arrivals :
    iter 97 133560082 = 1 ∧ iter 135 1202040737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133560082 ↔ P 1202040737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 133560082 = iter 134 1202040737 := by
  decide +kernel
/-- Cell 6 at j = 3623: u = 99 + 3623*128 = 463843, B = 267173650, arrivals 144/128. -/
theorem cell6_arrivals :
    iter 144 267173650 = 1 ∧ iter 128 2404562849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267173650 ↔ P 2404562849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 267173650 = iter 143 2404562849 := by
  decide +kernel
/-- Cell 7 at j = 3623: u = 35 + 3623*256 = 927523, B = 534253330, arrivals 99/137. -/
theorem cell7_arrivals :
    iter 99 534253330 = 1 ∧ iter 137 4808279969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534253330 ↔ P 4808279969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 534253330 = iter 136 4808279969 := by
  decide +kernel
/-- Cell 8 at j = 3623: u = 419 + 3623*512 = 1855395, B = 1068707602, arrivals 157/146. -/
theorem cell8_arrivals :
    iter 157 1068707602 = 1 ∧ iter 146 9618368417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068707602 ↔ P 9618368417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1068707602 ≠ iter k 9618368417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3623: u = 675 + 3623*1024 = 3710627, B = 2137321234, arrivals 139/147. -/
theorem cell9_arrivals :
    iter 139 2137321234 = 1 ∧ iter 147 19235891105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137321234 ↔ P 19235891105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2137321234 = iter 146 19235891105 := by
  decide +kernel
/-- Cell 10 at j = 3623: u = 163 + 3623*2048 = 7420067, B = 4273958674, arrivals 102/102. -/
theorem cell10_arrivals :
    iter 102 4273958674 = 1 ∧ iter 102 38465628065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4273958674 ↔ P 38465628065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 10064. -/
theorem cell10_meet : iter 71 4273958674 = iter 71 38465628065 := by
  decide +kernel
/-- Cell 11 at j = 3623: u = 1187 + 3623*4096 = 14840995, B = 8548413202, arrivals 149/187. -/
theorem cell11_arrivals :
    iter 149 8548413202 = 1 ∧ iter 187 76935718817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8548413202 ↔ P 76935718817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8548413202 = iter 186 76935718817 := by
  decide +kernel
/-- Cell 12 at j = 3623: u = 7331 + 3623*8192 = 29686947, B = 17099681554, arrivals 188/207. -/
theorem cell12_arrivals :
    iter 188 17099681554 = 1 ∧ iter 207 153897133985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17099681554 ↔ P 153897133985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17099681554 ≠ iter k 153897133985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3623: u = 3235 + 3623*16384 = 59362467, B = 34192781074, arrivals 143/311. -/
theorem cell13_arrivals :
    iter 143 34192781074 = 1 ∧ iter 311 307735029665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34192781074 ↔ P 307735029665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 310, value 2. -/
theorem cell13_meet : iter 310 34192781074 = iter 310 307735029665 := by
  decide +kernel
/-- Cell 14 at j = 3623: u = 11427 + 3623*32768 = 118729891, B = 68388417298, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 68388417298 = 1 ∧ iter 209 615495755681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68388417298 ↔ P 615495755681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 12379574. -/
theorem cell14_meet : iter 79 68388417298 = iter 79 615495755681 := by
  decide +kernel
/-- Cell 16 at j = 3623: u = 27811 + 3623*131072 = 474901667, B = 273543360274, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 273543360274 = 1 ∧ iter 165 2461890242465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273543360274 ↔ P 2461890242465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 406165115. -/
theorem cell16_meet : iter 30 273543360274 = iter 30 2461890242465 := by
  decide +kernel
/-- Cell 17 at j = 3623: u = 224419 + 3623*262144 = 949972131, B = 547183947538, arrivals 155/212. -/
theorem cell17_arrivals :
    iter 155 547183947538 = 1 ∧ iter 212 4924655527841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547183947538 ↔ P 4924655527841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 547183947538 ≠ iter k 4924655527841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3623: u = 93347 + 3623*524288 = 1899588771, B = 1094163132178, arrivals 156/175. -/
theorem cell18_arrivals :
    iter 156 1094163132178 = 1 ∧ iter 175 9847468189601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094163132178 ↔ P 9847468189601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1094163132178 ≠ iter k 9847468189601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3623: u = 409824419 + 3623*452984832 = 1641573870755, B = 945546549554962, arrivals 302/199. -/
theorem cell28_arrivals :
    iter 302 945546549554962 = 1 ∧ iter 199 8509918945994657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945546549554962 ↔ P 8509918945994657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 945546549554962 ≠ iter k 8509918945994657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3623: [1, 3, 4, 8, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8348050 ≠ iter k 75132449 ∧
    iter k 33395986 ≠ iter k 300563873 ∧
    iter k 66790162 ≠ iter k 601111457 ∧
    iter k 1068707602 ≠ iter k 9618368417 ∧
    iter k 17099681554 ≠ iter k 153897133985 ∧
    iter k 547183947538 ≠ iter k 4924655527841 ∧
    iter k 1094163132178 ≠ iter k 9847468189601 ∧
    iter k 945546549554962 ≠ iter k 8509918945994657 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3623
