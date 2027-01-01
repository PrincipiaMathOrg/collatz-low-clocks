set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1643.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1643, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1643 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1643.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1643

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










/-- Cell 0 at j = 1643: u = 0 + 1643*2 = 3286, B = 1892818, arrivals 75/94. -/
theorem cell0_arrivals :
    iter 75 1892818 = 1 ∧ iter 94 17035361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1892818 ↔ P 17035361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1892818 ≠ iter k 17035361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1643: u = 1 + 1643*4 = 6573, B = 3786130, arrivals 76/71. -/
theorem cell1_arrivals :
    iter 76 3786130 = 1 ∧ iter 71 34075169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3786130 ↔ P 34075169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3786130 ≠ iter k 34075169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1643: u = 7 + 1643*8 = 13151, B = 7575058, arrivals 72/72. -/
theorem cell2_arrivals :
    iter 72 7575058 = 1 ∧ iter 72 68175521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7575058 ↔ P 68175521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 40538. -/
theorem cell2_meet : iter 44 7575058 = iter 44 68175521 := by
  decide +kernel
/-- Cell 3 at j = 1643: u = 11 + 1643*16 = 26299, B = 15148306, arrivals 200/108. -/
theorem cell3_arrivals :
    iter 200 15148306 = 1 ∧ iter 108 136334753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15148306 ↔ P 136334753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 199, value 2. -/
theorem cell3_meet : iter 199 15148306 = iter 199 136334753 := by
  decide +kernel
/-- Cell 4 at j = 1643: u = 19 + 1643*32 = 52595, B = 30294802, arrivals 79/174. -/
theorem cell4_arrivals :
    iter 79 30294802 = 1 ∧ iter 174 272653217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30294802 ↔ P 272653217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30294802 ≠ iter k 272653217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1643: u = 3 + 1643*64 = 105155, B = 60569362, arrivals 164/110. -/
theorem cell5_arrivals :
    iter 164 60569362 = 1 ∧ iter 110 545124257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60569362 ↔ P 545124257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 60569362 = iter 163 545124257 := by
  decide +kernel
/-- Cell 6 at j = 1643: u = 99 + 1643*128 = 210403, B = 121192210, arrivals 184/184. -/
theorem cell6_arrivals :
    iter 184 121192210 = 1 ∧ iter 184 1090729889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121192210 ↔ P 1090729889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 648551. -/
theorem cell6_meet : iter 44 121192210 = iter 44 1090729889 := by
  decide +kernel
/-- Cell 7 at j = 1643: u = 35 + 1643*256 = 420643, B = 242290450, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 242290450 = 1 ∧ iter 139 2180614049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242290450 ↔ P 2180614049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 122798045. -/
theorem cell7_meet : iter 20 242290450 = iter 20 2180614049 := by
  decide +kernel
/-- Cell 8 at j = 1643: u = 419 + 1643*512 = 841635, B = 484781842, arrivals 205/205. -/
theorem cell8_arrivals :
    iter 205 484781842 = 1 ∧ iter 205 4363036577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484781842 ↔ P 4363036577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 6478364. -/
theorem cell8_meet : iter 30 484781842 = iter 30 4363036577 := by
  decide +kernel
/-- Cell 9 at j = 1643: u = 675 + 1643*1024 = 1683107, B = 969469714, arrivals 187/114. -/
theorem cell9_arrivals :
    iter 187 969469714 = 1 ∧ iter 114 8725227425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969469714 ↔ P 8725227425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 969469714 ≠ iter k 8725227425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1643: u = 163 + 1643*2048 = 3365027, B = 1938255634, arrivals 142/169. -/
theorem cell10_arrivals :
    iter 142 1938255634 = 1 ∧ iter 169 17444300705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1938255634 ↔ P 17444300705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1938255634 ≠ iter k 17444300705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1643: u = 1187 + 1643*4096 = 6730915, B = 3877007122, arrivals 170/208. -/
theorem cell11_arrivals :
    iter 170 3877007122 = 1 ∧ iter 208 34893064097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3877007122 ↔ P 34893064097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 207, value 2. -/
theorem cell11_meet : iter 207 3877007122 = iter 207 34893064097 := by
  decide +kernel
/-- Cell 12 at j = 1643: u = 7331 + 1643*8192 = 13466787, B = 7756869394, arrivals 82/182. -/
theorem cell12_arrivals :
    iter 82 7756869394 = 1 ∧ iter 182 69811824545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7756869394 ↔ P 69811824545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7756869394 = iter 181 69811824545 := by
  decide +kernel
/-- Cell 13 at j = 1643: u = 3235 + 1643*16384 = 26922147, B = 15507156754, arrivals 191/191. -/
theorem cell13_arrivals :
    iter 191 15507156754 = 1 ∧ iter 191 139564410785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15507156754 ↔ P 139564410785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 58283237. -/
theorem cell13_meet : iter 35 15507156754 = iter 35 139564410785 := by
  decide +kernel
/-- Cell 14 at j = 1643: u = 11427 + 1643*32768 = 53849251, B = 31017168658, arrivals 165/230. -/
theorem cell14_arrivals :
    iter 165 31017168658 = 1 ∧ iter 230 279154517921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31017168658 ↔ P 279154517921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31017168658 ≠ iter k 279154517921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1643: u = 27811 + 1643*131072 = 215379107, B = 124058365714, arrivals 170/110. -/
theorem cell16_arrivals :
    iter 170 124058365714 = 1 ∧ iter 110 1116525291425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124058365714 ↔ P 1116525291425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 124058365714 = iter 169 1116525291425 := by
  decide +kernel
/-- Cell 17 at j = 1643: u = 224419 + 1643*262144 = 430927011, B = 248213958418, arrivals 119/214. -/
theorem cell17_arrivals :
    iter 119 248213958418 = 1 ∧ iter 214 2233925625761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248213958418 ↔ P 2233925625761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 248213958418 ≠ iter k 2233925625761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1643: u = 93347 + 1643*524288 = 861498531, B = 496223153938, arrivals 188/215. -/
theorem cell18_arrivals :
    iter 188 496223153938 = 1 ∧ iter 215 4466008385441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496223153938 ↔ P 4466008385441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 496223153938 ≠ iter k 4466008385441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1643: u = 409824419 + 1643*452984832 = 744663903395, B = 428926408355602, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 428926408355602 = 1 ∧ iter 212 3860337675200417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428926408355602 ↔ P 3860337675200417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 20174110166. -/
theorem cell28_meet : iter 54 428926408355602 = iter 54 3860337675200417 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1643: [0, 1, 4, 9, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1892818 ≠ iter k 17035361 ∧
    iter k 3786130 ≠ iter k 34075169 ∧
    iter k 30294802 ≠ iter k 272653217 ∧
    iter k 969469714 ≠ iter k 8725227425 ∧
    iter k 1938255634 ≠ iter k 17444300705 ∧
    iter k 31017168658 ≠ iter k 279154517921 ∧
    iter k 248213958418 ≠ iter k 2233925625761 ∧
    iter k 496223153938 ≠ iter k 4466008385441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1643
