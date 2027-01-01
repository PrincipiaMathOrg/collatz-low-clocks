set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2317.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2317, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2317 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2317.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2317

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










/-- Cell 0 at j = 2317: u = 0 + 2317*2 = 4634, B = 2669266, arrivals 66/96. -/
theorem cell0_arrivals :
    iter 66 2669266 = 1 ∧ iter 96 24023393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2669266 ↔ P 24023393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2669266 = iter 95 24023393 := by
  decide +kernel
/-- Cell 1 at j = 2317: u = 1 + 2317*4 = 9269, B = 5339026, arrivals 170/132. -/
theorem cell1_arrivals :
    iter 170 5339026 = 1 ∧ iter 132 48051233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5339026 ↔ P 48051233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5339026 = iter 169 48051233 := by
  decide +kernel
/-- Cell 2 at j = 2317: u = 7 + 2317*8 = 18543, B = 10680850, arrivals 68/71. -/
theorem cell2_arrivals :
    iter 68 10680850 = 1 ∧ iter 71 96127649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10680850 ↔ P 96127649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10680850 ≠ iter k 96127649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2317: u = 11 + 2317*16 = 37083, B = 21359890, arrivals 172/137. -/
theorem cell3_arrivals :
    iter 172 21359890 = 1 ∧ iter 137 192239009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21359890 ↔ P 192239009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21359890 ≠ iter k 192239009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2317: u = 19 + 2317*32 = 74163, B = 42717970, arrivals 173/116. -/
theorem cell4_arrivals :
    iter 173 42717970 = 1 ∧ iter 116 384461729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42717970 ↔ P 384461729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42717970 ≠ iter k 384461729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2317: u = 3 + 2317*64 = 148291, B = 85415698, arrivals 139/139. -/
theorem cell5_arrivals :
    iter 139 85415698 = 1 ∧ iter 139 768741281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85415698 ↔ P 768741281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 24683147. -/
theorem cell5_meet : iter 43 85415698 = iter 43 768741281 := by
  decide +kernel
/-- Cell 6 at j = 2317: u = 99 + 2317*128 = 296675, B = 170884882, arrivals 175/175. -/
theorem cell6_arrivals :
    iter 175 170884882 = 1 ∧ iter 175 1537963937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170884882 ↔ P 1537963937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 1712711. -/
theorem cell6_meet : iter 32 170884882 = iter 32 1537963937 := by
  decide +kernel
/-- Cell 7 at j = 2317: u = 35 + 2317*256 = 593187, B = 341675794, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 341675794 = 1 ∧ iter 176 3075082145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341675794 ↔ P 3075082145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 77, value 9164. -/
theorem cell7_meet : iter 77 341675794 = iter 77 3075082145 := by
  decide +kernel
/-- Cell 8 at j = 2317: u = 419 + 2317*512 = 1186723, B = 683552530, arrivals 131/215. -/
theorem cell8_arrivals :
    iter 131 683552530 = 1 ∧ iter 215 6151972769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683552530 ↔ P 6151972769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 214, value 2. -/
theorem cell8_meet : iter 214 683552530 = iter 214 6151972769 := by
  decide +kernel
/-- Cell 9 at j = 2317: u = 675 + 2317*1024 = 2373283, B = 1367011090, arrivals 216/205. -/
theorem cell9_arrivals :
    iter 216 1367011090 = 1 ∧ iter 205 12303099809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1367011090 ↔ P 12303099809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1367011090 ≠ iter k 12303099809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2317: u = 163 + 2317*2048 = 4745379, B = 2733338386, arrivals 179/160. -/
theorem cell10_arrivals :
    iter 179 2733338386 = 1 ∧ iter 160 24600045473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2733338386 ↔ P 24600045473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2733338386 ≠ iter k 24600045473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2317: u = 1187 + 2317*4096 = 9491619, B = 5467172626, arrivals 191/123. -/
theorem cell11_arrivals :
    iter 191 5467172626 = 1 ∧ iter 123 49204553633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5467172626 ↔ P 49204553633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5467172626 = iter 190 49204553633 := by
  decide +kernel
/-- Cell 12 at j = 2317: u = 7331 + 2317*8192 = 18988195, B = 10937200402, arrivals 181/162. -/
theorem cell12_arrivals :
    iter 181 10937200402 = 1 ∧ iter 162 98434803617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10937200402 ↔ P 98434803617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10937200402 ≠ iter k 98434803617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2317: u = 3235 + 2317*16384 = 37964963, B = 21867818770, arrivals 109/163. -/
theorem cell13_arrivals :
    iter 109 21867818770 = 1 ∧ iter 163 196810368929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21867818770 ↔ P 196810368929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 21867818770 = iter 162 196810368929 := by
  decide +kernel
/-- Cell 14 at j = 2317: u = 11427 + 2317*32768 = 75934883, B = 43738492690, arrivals 248/202. -/
theorem cell14_arrivals :
    iter 248 43738492690 = 1 ∧ iter 202 393646434209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43738492690 ↔ P 393646434209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 247, value 2. -/
theorem cell14_meet : iter 247 43738492690 = iter 247 393646434209 := by
  decide +kernel
/-- Cell 16 at j = 2317: u = 27811 + 2317*131072 = 303721635, B = 174943661842, arrivals 112/166. -/
theorem cell16_arrivals :
    iter 112 174943661842 = 1 ∧ iter 166 1574492956577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174943661842 ↔ P 1574492956577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 174943661842 = iter 165 1574492956577 := by
  decide +kernel
/-- Cell 17 at j = 2317: u = 224419 + 2317*262144 = 607612067, B = 349984550674, arrivals 148/213. -/
theorem cell17_arrivals :
    iter 148 349984550674 = 1 ∧ iter 213 3149860956065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349984550674 ↔ P 3149860956065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 349984550674 ≠ iter k 3149860956065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2317: u = 93347 + 2317*524288 = 1214868643, B = 699764338450, arrivals 114/225. -/
theorem cell18_arrivals :
    iter 114 699764338450 = 1 ∧ iter 225 6297879046049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699764338450 ↔ P 6297879046049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 699764338450 ≠ iter k 6297879046049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2317: u = 409824419 + 2317*452984832 = 1049975680163, B = 604785991773970, arrivals 230/379. -/
theorem cell28_arrivals :
    iter 230 604785991773970 = 1 ∧ iter 379 5443073925965729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604785991773970 ↔ P 5443073925965729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 604785991773970 ≠ iter k 5443073925965729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2317: [2, 3, 4, 9, 10, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10680850 ≠ iter k 96127649 ∧
    iter k 21359890 ≠ iter k 192239009 ∧
    iter k 42717970 ≠ iter k 384461729 ∧
    iter k 1367011090 ≠ iter k 12303099809 ∧
    iter k 2733338386 ≠ iter k 24600045473 ∧
    iter k 10937200402 ≠ iter k 98434803617 ∧
    iter k 349984550674 ≠ iter k 3149860956065 ∧
    iter k 699764338450 ≠ iter k 6297879046049 ∧
    iter k 604785991773970 ≠ iter k 5443073925965729 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2317
