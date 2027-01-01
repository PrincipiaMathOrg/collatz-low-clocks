set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3331.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3331, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3331 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3331.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3331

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










/-- Cell 0 at j = 3331: u = 0 + 3331*2 = 6662, B = 3837394, arrivals 114/141. -/
theorem cell0_arrivals :
    iter 114 3837394 = 1 ∧ iter 141 34536545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3837394 ↔ P 34536545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3837394 ≠ iter k 34536545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3331: u = 1 + 3331*4 = 13325, B = 7675282, arrivals 77/142. -/
theorem cell1_arrivals :
    iter 77 7675282 = 1 ∧ iter 142 69077537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7675282 ↔ P 69077537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7675282 ≠ iter k 69077537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3331: u = 7 + 3331*8 = 26655, B = 15353362, arrivals 78/124. -/
theorem cell2_arrivals :
    iter 78 15353362 = 1 ∧ iter 124 138180257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15353362 ↔ P 138180257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15353362 = iter 123 138180257 := by
  decide +kernel
/-- Cell 3 at j = 3331: u = 11 + 3331*16 = 53307, B = 30704914, arrivals 182/125. -/
theorem cell3_arrivals :
    iter 182 30704914 = 1 ∧ iter 125 276344225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30704914 ↔ P 276344225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30704914 ≠ iter k 276344225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3331: u = 19 + 3331*32 = 106611, B = 61408018, arrivals 156/183. -/
theorem cell4_arrivals :
    iter 156 61408018 = 1 ∧ iter 183 552672161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61408018 ↔ P 552672161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61408018 ≠ iter k 552672161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3331: u = 3 + 3331*64 = 213187, B = 122795794, arrivals 119/165. -/
theorem cell5_arrivals :
    iter 119 122795794 = 1 ∧ iter 165 1105162145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122795794 ↔ P 1105162145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 122795794 = iter 164 1105162145 := by
  decide +kernel
/-- Cell 6 at j = 3331: u = 99 + 3331*128 = 426467, B = 245645074, arrivals 231/158. -/
theorem cell6_arrivals :
    iter 231 245645074 = 1 ∧ iter 158 2210805665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245645074 ↔ P 2210805665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 245645074 ≠ iter k 2210805665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3331: u = 35 + 3331*256 = 852771, B = 491196178, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 491196178 = 1 ∧ iter 143 4420765601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491196178 ↔ P 4420765601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 1505. -/
theorem cell7_meet : iter 115 491196178 = iter 115 4420765601 := by
  decide +kernel
/-- Cell 8 at j = 3331: u = 419 + 3331*512 = 1705891, B = 982593298, arrivals 76/141. -/
theorem cell8_arrivals :
    iter 76 982593298 = 1 ∧ iter 141 8843339681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982593298 ↔ P 8843339681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 982593298 ≠ iter k 8843339681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3331: u = 675 + 3331*1024 = 3411619, B = 1965092626, arrivals 150/188. -/
theorem cell9_arrivals :
    iter 150 1965092626 = 1 ∧ iter 188 17685833633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1965092626 ↔ P 17685833633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1965092626 = iter 187 17685833633 := by
  decide +kernel
/-- Cell 10 at j = 3331: u = 163 + 3331*2048 = 6822051, B = 3929501458, arrivals 189/189. -/
theorem cell10_arrivals :
    iter 189 3929501458 = 1 ∧ iter 189 35365513121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3929501458 ↔ P 35365513121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 107, value 470. -/
theorem cell10_meet : iter 107 3929501458 = iter 107 35365513121 := by
  decide +kernel
/-- Cell 11 at j = 3331: u = 1187 + 3331*4096 = 13644963, B = 7859498770, arrivals 190/198. -/
theorem cell11_arrivals :
    iter 190 7859498770 = 1 ∧ iter 198 70735488929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7859498770 ↔ P 70735488929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 7859498770 = iter 197 70735488929 := by
  decide +kernel
/-- Cell 12 at j = 3331: u = 7331 + 3331*8192 = 27294883, B = 15721852690, arrivals 248/134. -/
theorem cell12_arrivals :
    iter 248 15721852690 = 1 ∧ iter 134 141496674209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15721852690 ↔ P 141496674209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 15721852690 = iter 247 141496674209 := by
  decide +kernel
/-- Cell 13 at j = 3331: u = 3235 + 3331*16384 = 54578339, B = 31437123346, arrivals 173/165. -/
theorem cell13_arrivals :
    iter 173 31437123346 = 1 ∧ iter 165 282934110113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31437123346 ↔ P 282934110113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 31437123346 = iter 172 282934110113 := by
  decide +kernel
/-- Cell 14 at j = 3331: u = 11427 + 3331*32768 = 109161635, B = 62877101842, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 62877101842 = 1 ∧ iter 193 565893916577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62877101842 ↔ P 565893916577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 18758. -/
theorem cell14_meet : iter 93 62877101842 = iter 93 565893916577 := by
  decide +kernel
/-- Cell 16 at j = 3331: u = 27811 + 3331*131072 = 436628643, B = 251498098450, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 251498098450 = 1 ∧ iter 152 2263482886049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251498098450 ↔ P 2263482886049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 66462815. -/
theorem cell16_meet : iter 42 251498098450 = iter 42 2263482886049 := by
  decide +kernel
/-- Cell 17 at j = 3331: u = 224419 + 3331*262144 = 873426083, B = 503093423890, arrivals 104/215. -/
theorem cell17_arrivals :
    iter 104 503093423890 = 1 ∧ iter 215 4527840815009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503093423890 ↔ P 4527840815009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 503093423890 ≠ iter k 4527840815009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3331: u = 93347 + 3331*524288 = 1746496675, B = 1005982084882, arrivals 151/170. -/
theorem cell18_arrivals :
    iter 151 1005982084882 = 1 ∧ iter 170 9053838763937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005982084882 ↔ P 9053838763937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1005982084882 ≠ iter k 9053838763937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3331: u = 409824419 + 3331*452984832 = 1509302299811, B = 869358124691218, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 869358124691218 = 1 ∧ iter 259 7824223122220961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869358124691218 ↔ P 7824223122220961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 10769214314. -/
theorem cell28_meet : iter 48 869358124691218 = iter 48 7824223122220961 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3331: [0, 1, 3, 4, 6, 8, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3837394 ≠ iter k 34536545 ∧
    iter k 7675282 ≠ iter k 69077537 ∧
    iter k 30704914 ≠ iter k 276344225 ∧
    iter k 61408018 ≠ iter k 552672161 ∧
    iter k 245645074 ≠ iter k 2210805665 ∧
    iter k 982593298 ≠ iter k 8843339681 ∧
    iter k 503093423890 ≠ iter k 4527840815009 ∧
    iter k 1005982084882 ≠ iter k 9053838763937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3331
