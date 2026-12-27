set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1019.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1019, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1019 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1019.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1019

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










/-- Cell 0 at j = 1019: u = 0 + 1019*2 = 2038, B = 1173970, arrivals 125/68. -/
theorem cell0_arrivals :
    iter 125 1173970 = 1 ∧ iter 68 10565729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173970 ↔ P 10565729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1173970 ≠ iter k 10565729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1019: u = 1 + 1019*4 = 4077, B = 2348434, arrivals 126/145. -/
theorem cell1_arrivals :
    iter 126 2348434 = 1 ∧ iter 145 21135905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2348434 ↔ P 21135905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2348434 ≠ iter k 21135905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1019: u = 7 + 1019*8 = 8159, B = 4699666, arrivals 116/119. -/
theorem cell2_arrivals :
    iter 116 4699666 = 1 ∧ iter 119 42296993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4699666 ↔ P 42296993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4699666 ≠ iter k 42296993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1019: u = 11 + 1019*16 = 16315, B = 9397522, arrivals 147/120. -/
theorem cell3_arrivals :
    iter 147 9397522 = 1 ∧ iter 120 84577697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9397522 ↔ P 84577697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9397522 ≠ iter k 84577697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1019: u = 19 + 1019*32 = 32627, B = 18793234, arrivals 148/121. -/
theorem cell4_arrivals :
    iter 148 18793234 = 1 ∧ iter 121 169139105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18793234 ↔ P 169139105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18793234 ≠ iter k 169139105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1019: u = 3 + 1019*64 = 65219, B = 37566226, arrivals 138/111. -/
theorem cell5_arrivals :
    iter 138 37566226 = 1 ∧ iter 111 338096033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37566226 ↔ P 338096033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37566226 ≠ iter k 338096033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1019: u = 99 + 1019*128 = 130531, B = 75185938, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 75185938 = 1 ∧ iter 150 676673441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75185938 ↔ P 676673441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 2260676. -/
theorem cell6_meet : iter 32 75185938 = iter 32 676673441 := by
  decide +kernel
/-- Cell 7 at j = 1019: u = 35 + 1019*256 = 260899, B = 150277906, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 150277906 = 1 ∧ iter 178 1352501153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150277906 ↔ P 1352501153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 114246146. -/
theorem cell7_meet : iter 21 150277906 = iter 21 1352501153 := by
  decide +kernel
/-- Cell 8 at j = 1019: u = 419 + 1019*512 = 522147, B = 300756754, arrivals 122/152. -/
theorem cell8_arrivals :
    iter 122 300756754 = 1 ∧ iter 152 2706810785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300756754 ↔ P 2706810785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 300756754 = iter 151 2706810785 := by
  decide +kernel
/-- Cell 9 at j = 1019: u = 675 + 1019*1024 = 1044131, B = 601419538, arrivals 126/199. -/
theorem cell9_arrivals :
    iter 126 601419538 = 1 ∧ iter 199 5412775841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601419538 ↔ P 5412775841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 601419538 ≠ iter k 5412775841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1019: u = 163 + 1019*2048 = 2087075, B = 1202155282, arrivals 162/143. -/
theorem cell10_arrivals :
    iter 162 1202155282 = 1 ∧ iter 143 10819397537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202155282 ↔ P 10819397537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1202155282 ≠ iter k 10819397537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1019: u = 1187 + 1019*4096 = 4175011, B = 2404806418, arrivals 182/144. -/
theorem cell11_arrivals :
    iter 182 2404806418 = 1 ∧ iter 144 21643257761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2404806418 ↔ P 21643257761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 2404806418 = iter 181 21643257761 := by
  decide +kernel
/-- Cell 12 at j = 1019: u = 7331 + 1019*8192 = 8354979, B = 4812467986, arrivals 202/202. -/
theorem cell12_arrivals :
    iter 202 4812467986 = 1 ∧ iter 202 43312211873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4812467986 ↔ P 43312211873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 81, value 653366. -/
theorem cell12_meet : iter 81 4812467986 = iter 81 43312211873 := by
  decide +kernel
/-- Cell 13 at j = 1019: u = 3235 + 1019*16384 = 16698531, B = 9618353938, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 9618353938 = 1 ∧ iter 184 86565185441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9618353938 ↔ P 86565185441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2657. -/
theorem cell13_meet : iter 147 9618353938 = iter 147 86565185441 := by
  decide +kernel
/-- Cell 14 at j = 1019: u = 11427 + 1019*32768 = 33402019, B = 19239563026, arrivals 147/231. -/
theorem cell14_arrivals :
    iter 147 19239563026 = 1 ∧ iter 231 173156067233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19239563026 ↔ P 173156067233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 19239563026 = iter 230 173156067233 := by
  decide +kernel
/-- Cell 16 at j = 1019: u = 27811 + 1019*131072 = 133590179, B = 76947943186, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 76947943186 = 1 ∧ iter 133 692531488673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76947943186 ↔ P 692531488673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 152339384. -/
theorem cell16_meet : iter 28 76947943186 = iter 28 692531488673 := by
  decide +kernel
/-- Cell 17 at j = 1019: u = 224419 + 1019*262144 = 267349155, B = 153993113362, arrivals 207/150. -/
theorem cell17_arrivals :
    iter 207 153993113362 = 1 ∧ iter 150 1385938020257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153993113362 ↔ P 1385938020257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 153993113362 ≠ iter k 1385938020257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1019: u = 93347 + 1019*524288 = 534342819, B = 307781463826, arrivals 135/227. -/
theorem cell18_arrivals :
    iter 135 307781463826 = 1 ∧ iter 227 2770033174433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307781463826 ↔ P 2770033174433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 307781463826 = iter 226 2770033174433 := by
  decide +kernel
/-- Cell 28 at j = 1019: u = 409824419 + 1019*452984832 = 462001368227, B = 266112788098834, arrivals 251/270. -/
theorem cell28_arrivals :
    iter 251 266112788098834 = 1 ∧ iter 270 2395015092889505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266112788098834 ↔ P 2395015092889505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 266112788098834 ≠ iter k 2395015092889505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1019: [0, 1, 2, 3, 4, 5, 9, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1173970 ≠ iter k 10565729 ∧
    iter k 2348434 ≠ iter k 21135905 ∧
    iter k 4699666 ≠ iter k 42296993 ∧
    iter k 9397522 ≠ iter k 84577697 ∧
    iter k 18793234 ≠ iter k 169139105 ∧
    iter k 37566226 ≠ iter k 338096033 ∧
    iter k 601419538 ≠ iter k 5412775841 ∧
    iter k 1202155282 ≠ iter k 10819397537 ∧
    iter k 153993113362 ≠ iter k 1385938020257 ∧
    iter k 266112788098834 ≠ iter k 2395015092889505 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1019
