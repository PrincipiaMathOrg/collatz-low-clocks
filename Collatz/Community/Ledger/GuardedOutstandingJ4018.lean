set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4018.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4018, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4018 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4018.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4018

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










/-- Cell 0 at j = 4018: u = 0 + 4018*2 = 8036, B = 4628818, arrivals 154/127. -/
theorem cell0_arrivals :
    iter 154 4628818 = 1 ∧ iter 127 41659361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4628818 ↔ P 41659361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4628818 ≠ iter k 41659361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4018: u = 1 + 4018*4 = 16073, B = 9258130, arrivals 55/55. -/
theorem cell1_arrivals :
    iter 55 9258130 = 1 ∧ iter 55 83323169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9258130 ↔ P 83323169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 130340. -/
theorem cell1_meet : iter 22 9258130 = iter 22 83323169 := by
  decide +kernel
/-- Cell 2 at j = 4018: u = 7 + 4018*8 = 32151, B = 18519058, arrivals 129/156. -/
theorem cell2_arrivals :
    iter 129 18519058 = 1 ∧ iter 156 166671521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18519058 ↔ P 166671521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18519058 ≠ iter k 166671521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4018: u = 11 + 4018*16 = 64299, B = 37036306, arrivals 57/138. -/
theorem cell3_arrivals :
    iter 57 37036306 = 1 ∧ iter 138 333326753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37036306 ↔ P 333326753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37036306 ≠ iter k 333326753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4018: u = 19 + 4018*32 = 128595, B = 74070802, arrivals 169/234. -/
theorem cell4_arrivals :
    iter 169 74070802 = 1 ∧ iter 234 666637217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74070802 ↔ P 666637217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74070802 ≠ iter k 666637217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4018: u = 3 + 4018*64 = 257155, B = 148121362, arrivals 124/143. -/
theorem cell5_arrivals :
    iter 124 148121362 = 1 ∧ iter 143 1333092257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148121362 ↔ P 1333092257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148121362 ≠ iter k 1333092257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4018: u = 99 + 4018*128 = 514403, B = 296296210, arrivals 236/141. -/
theorem cell6_arrivals :
    iter 236 296296210 = 1 ∧ iter 141 2666665889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296296210 ↔ P 2666665889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 296296210 ≠ iter k 2666665889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4018: u = 35 + 4018*256 = 1028643, B = 592498450, arrivals 145/172. -/
theorem cell7_arrivals :
    iter 145 592498450 = 1 ∧ iter 172 5332486049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592498450 ↔ P 5332486049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 592498450 ≠ iter k 5332486049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4018: u = 419 + 4018*512 = 2057635, B = 1185197842, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1185197842 = 1 ∧ iter 154 10666780577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185197842 ↔ P 10666780577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 200227970. -/
theorem cell8_meet : iter 20 1185197842 = iter 20 10666780577 := by
  decide +kernel
/-- Cell 9 at j = 4018: u = 675 + 4018*1024 = 4115107, B = 2370301714, arrivals 101/144. -/
theorem cell9_arrivals :
    iter 101 2370301714 = 1 ∧ iter 144 21332715425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2370301714 ↔ P 21332715425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2370301714 ≠ iter k 21332715425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4018: u = 163 + 4018*2048 = 8229027, B = 4739919634, arrivals 137/132. -/
theorem cell10_arrivals :
    iter 137 4739919634 = 1 ∧ iter 132 42659276705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4739919634 ↔ P 42659276705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4739919634 ≠ iter k 42659276705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4018: u = 1187 + 4018*4096 = 16458915, B = 9480335122, arrivals 119/203. -/
theorem cell11_arrivals :
    iter 119 9480335122 = 1 ∧ iter 203 85323016097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9480335122 ↔ P 85323016097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9480335122 = iter 202 85323016097 := by
  decide +kernel
/-- Cell 12 at j = 4018: u = 7331 + 4018*8192 = 32922787, B = 18963525394, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 18963525394 = 1 ∧ iter 166 170671728545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18963525394 ↔ P 170671728545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 4228409. -/
theorem cell12_meet : iter 47 18963525394 = iter 47 170671728545 := by
  decide +kernel
/-- Cell 13 at j = 4018: u = 3235 + 4018*16384 = 65834147, B = 37920468754, arrivals 167/151. -/
theorem cell13_arrivals :
    iter 167 37920468754 = 1 ∧ iter 151 341284218785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37920468754 ↔ P 341284218785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 37920468754 = iter 166 341284218785 := by
  decide +kernel
/-- Cell 14 at j = 4018: u = 11427 + 4018*32768 = 131673251, B = 75843792658, arrivals 149/122. -/
theorem cell14_arrivals :
    iter 149 75843792658 = 1 ∧ iter 122 682594133921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75843792658 ↔ P 682594133921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75843792658 ≠ iter k 682594133921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4018: u = 27811 + 4018*131072 = 526675107, B = 303364861714, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 303364861714 = 1 ∧ iter 124 2730283755425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303364861714 ↔ P 2730283755425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 53446349. -/
theorem cell16_meet : iter 41 303364861714 = iter 41 2730283755425 := by
  decide +kernel
/-- Cell 17 at j = 4018: u = 224419 + 4018*262144 = 1053519011, B = 606826950418, arrivals 163/331. -/
theorem cell17_arrivals :
    iter 163 606826950418 = 1 ∧ iter 331 5461442553761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606826950418 ↔ P 5461442553761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 330, value 2. -/
theorem cell17_meet : iter 330 606826950418 = iter 330 5461442553761 := by
  decide +kernel
/-- Cell 18 at j = 4018: u = 93347 + 4018*524288 = 2106682531, B = 1213449137938, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 1213449137938 = 1 ∧ iter 164 10921042241441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213449137938 ↔ P 10921042241441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 541139681. -/
theorem cell18_meet : iter 46 1213449137938 = iter 46 10921042241441 := by
  decide +kernel
/-- Cell 28 at j = 4018: u = 409824419 + 4018*452984832 = 1820502879395, B = 1048609658531602, arrivals 234/299. -/
theorem cell28_arrivals :
    iter 234 1048609658531602 = 1 ∧ iter 299 9437486926784417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048609658531602 ↔ P 9437486926784417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1048609658531602 ≠ iter k 9437486926784417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4018: [0, 2, 3, 4, 5, 6, 7, 9, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4628818 ≠ iter k 41659361 ∧
    iter k 18519058 ≠ iter k 166671521 ∧
    iter k 37036306 ≠ iter k 333326753 ∧
    iter k 74070802 ≠ iter k 666637217 ∧
    iter k 148121362 ≠ iter k 1333092257 ∧
    iter k 296296210 ≠ iter k 2666665889 ∧
    iter k 592498450 ≠ iter k 5332486049 ∧
    iter k 2370301714 ≠ iter k 21332715425 ∧
    iter k 4739919634 ≠ iter k 42659276705 ∧
    iter k 75843792658 ≠ iter k 682594133921 ∧
    iter k 1048609658531602 ≠ iter k 9437486926784417 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4018
