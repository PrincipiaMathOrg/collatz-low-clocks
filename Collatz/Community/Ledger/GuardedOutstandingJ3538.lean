set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3538.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3538, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3538 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3538.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3538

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










/-- Cell 0 at j = 3538: u = 0 + 3538*2 = 7076, B = 4075858, arrivals 95/130. -/
theorem cell0_arrivals :
    iter 95 4075858 = 1 ∧ iter 130 36682721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4075858 ↔ P 36682721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4075858 ≠ iter k 36682721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3538: u = 1 + 3538*4 = 14153, B = 8152210, arrivals 150/131. -/
theorem cell1_arrivals :
    iter 150 8152210 = 1 ∧ iter 131 73369889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8152210 ↔ P 73369889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8152210 ≠ iter k 73369889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3538: u = 7 + 3538*8 = 28311, B = 16307218, arrivals 78/132. -/
theorem cell2_arrivals :
    iter 78 16307218 = 1 ∧ iter 132 146764961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16307218 ↔ P 146764961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16307218 = iter 131 146764961 := by
  decide +kernel
/-- Cell 3 at j = 3538: u = 11 + 3538*16 = 56619, B = 32612626, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 32612626 = 1 ∧ iter 152 293513633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32612626 ↔ P 293513633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 9297443. -/
theorem cell3_meet : iter 24 32612626 = iter 24 293513633 := by
  decide +kernel
/-- Cell 4 at j = 3538: u = 19 + 3538*32 = 113235, B = 65223442, arrivals 80/134. -/
theorem cell4_arrivals :
    iter 80 65223442 = 1 ∧ iter 134 587010977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65223442 ↔ P 587010977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 65223442 = iter 133 587010977 := by
  decide +kernel
/-- Cell 5 at j = 3538: u = 3 + 3538*64 = 226435, B = 130426642, arrivals 303/154. -/
theorem cell5_arrivals :
    iter 303 130426642 = 1 ∧ iter 154 1173839777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130426642 ↔ P 1173839777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 130426642 ≠ iter k 1173839777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3538: u = 99 + 3538*128 = 452963, B = 260906770, arrivals 101/277. -/
theorem cell6_arrivals :
    iter 101 260906770 = 1 ∧ iter 277 2348160929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260906770 ↔ P 2348160929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 276, value 2. -/
theorem cell6_meet : iter 276 260906770 = iter 276 2348160929 := by
  decide +kernel
/-- Cell 7 at j = 3538: u = 35 + 3538*256 = 905763, B = 521719570, arrivals 99/156. -/
theorem cell7_arrivals :
    iter 99 521719570 = 1 ∧ iter 156 4695476129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521719570 ↔ P 4695476129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 521719570 ≠ iter k 4695476129 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3538: u = 419 + 3538*512 = 1811875, B = 1043640082, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 1043640082 = 1 ∧ iter 103 9392760737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043640082 ↔ P 9392760737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 176313125. -/
theorem cell8_meet : iter 20 1043640082 = iter 20 9392760737 := by
  decide +kernel
/-- Cell 9 at j = 3538: u = 675 + 3538*1024 = 3623587, B = 2087186194, arrivals 74/74. -/
theorem cell9_arrivals :
    iter 74 2087186194 = 1 ∧ iter 74 18784675745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2087186194 ↔ P 18784675745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 99171668. -/
theorem cell9_meet : iter 25 2087186194 = iter 25 18784675745 := by
  decide +kernel
/-- Cell 10 at j = 3538: u = 163 + 3538*2048 = 7245987, B = 4173688594, arrivals 140/308. -/
theorem cell10_arrivals :
    iter 140 4173688594 = 1 ∧ iter 308 37563197345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4173688594 ↔ P 37563197345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 307, value 2. -/
theorem cell10_meet : iter 307 4173688594 = iter 307 37563197345 := by
  decide +kernel
/-- Cell 11 at j = 3538: u = 1187 + 3538*4096 = 14492835, B = 8347873042, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8347873042 = 1 ∧ iter 198 75130857377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8347873042 ↔ P 75130857377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 397991. -/
theorem cell11_meet : iter 73 8347873042 = iter 73 75130857377 := by
  decide +kernel
/-- Cell 12 at j = 3538: u = 7331 + 3538*8192 = 28990627, B = 16698601234, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 16698601234 = 1 ∧ iter 142 150287411105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16698601234 ↔ P 150287411105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 40, value 52954805. -/
theorem cell12_meet : iter 40 16698601234 = iter 40 150287411105 := by
  decide +kernel
/-- Cell 13 at j = 3538: u = 3235 + 3538*16384 = 57969827, B = 33390620434, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 33390620434 = 1 ∧ iter 181 300515583905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33390620434 ↔ P 300515583905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 139, value 262298. -/
theorem cell13_meet : iter 139 33390620434 = iter 139 300515583905 := by
  decide +kernel
/-- Cell 14 at j = 3538: u = 11427 + 3538*32768 = 115944611, B = 66784096018, arrivals 144/147. -/
theorem cell14_arrivals :
    iter 144 66784096018 = 1 ∧ iter 147 601056864161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66784096018 ↔ P 601056864161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66784096018 ≠ iter k 601056864161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3538: u = 27811 + 3538*131072 = 463760547, B = 267126075154, arrivals 165/287. -/
theorem cell16_arrivals :
    iter 165 267126075154 = 1 ∧ iter 287 2404134676385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267126075154 ↔ P 2404134676385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 286, value 2. -/
theorem cell16_meet : iter 286 267126075154 = iter 286 2404134676385 := by
  decide +kernel
/-- Cell 17 at j = 3538: u = 224419 + 3538*262144 = 927689891, B = 534349377298, arrivals 112/174. -/
theorem cell17_arrivals :
    iter 112 534349377298 = 1 ∧ iter 174 4809144395681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534349377298 ↔ P 4809144395681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 534349377298 = iter 173 4809144395681 := by
  decide +kernel
/-- Cell 18 at j = 3538: u = 93347 + 3538*524288 = 1855024291, B = 1068493991698, arrivals 167/205. -/
theorem cell18_arrivals :
    iter 167 1068493991698 = 1 ∧ iter 205 9616445925281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068493991698 ↔ P 9616445925281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1068493991698 = iter 204 9616445925281 := by
  decide +kernel
/-- Cell 28 at j = 3538: u = 409824419 + 3538*452984832 = 1603070160035, B = 923368412180242, arrivals 218/229. -/
theorem cell28_arrivals :
    iter 218 923368412180242 = 1 ∧ iter 229 8310315709622177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923368412180242 ↔ P 8310315709622177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 923368412180242 ≠ iter k 8310315709622177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3538: [0, 1, 5, 7, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4075858 ≠ iter k 36682721 ∧
    iter k 8152210 ≠ iter k 73369889 ∧
    iter k 130426642 ≠ iter k 1173839777 ∧
    iter k 521719570 ≠ iter k 4695476129 ∧
    iter k 66784096018 ≠ iter k 601056864161 ∧
    iter k 923368412180242 ≠ iter k 8310315709622177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3538
