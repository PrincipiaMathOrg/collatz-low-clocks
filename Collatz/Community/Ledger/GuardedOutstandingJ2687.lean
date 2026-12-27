set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2687.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2687, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2687 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2687.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2687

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










/-- Cell 0 at j = 2687: u = 0 + 2687*2 = 5374, B = 3095506, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 3095506 = 1 ∧ iter 109 27859553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3095506 ↔ P 27859553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 176699. -/
theorem cell0_meet : iter 39 3095506 = iter 39 27859553 := by
  decide +kernel
/-- Cell 1 at j = 2687: u = 1 + 2687*4 = 10749, B = 6191506, arrivals 156/91. -/
theorem cell1_arrivals :
    iter 156 6191506 = 1 ∧ iter 91 55723553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6191506 ↔ P 55723553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6191506 ≠ iter k 55723553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2687: u = 7 + 2687*8 = 21503, B = 12385810, arrivals 149/149. -/
theorem cell2_arrivals :
    iter 149 12385810 = 1 ∧ iter 149 111472289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12385810 ↔ P 111472289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 124139. -/
theorem cell2_meet : iter 32 12385810 = iter 32 111472289 := by
  decide +kernel
/-- Cell 3 at j = 2687: u = 11 + 2687*16 = 43003, B = 24769810, arrivals 150/93. -/
theorem cell3_arrivals :
    iter 150 24769810 = 1 ∧ iter 93 222928289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24769810 ↔ P 222928289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24769810 ≠ iter k 222928289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2687: u = 19 + 2687*32 = 86003, B = 49537810, arrivals 67/216. -/
theorem cell4_arrivals :
    iter 67 49537810 = 1 ∧ iter 216 445840289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49537810 ↔ P 445840289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49537810 ≠ iter k 445840289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2687: u = 3 + 2687*64 = 171971, B = 99055378, arrivals 133/114. -/
theorem cell5_arrivals :
    iter 133 99055378 = 1 ∧ iter 114 891498401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99055378 ↔ P 891498401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99055378 ≠ iter k 891498401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2687: u = 99 + 2687*128 = 344035, B = 198164242, arrivals 115/134. -/
theorem cell6_arrivals :
    iter 115 198164242 = 1 ∧ iter 134 1783478177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198164242 ↔ P 1783478177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198164242 ≠ iter k 1783478177 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2687: u = 35 + 2687*256 = 687907, B = 396234514, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 396234514 = 1 ∧ iter 135 3566110625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396234514 ↔ P 3566110625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 89253434. -/
theorem cell7_meet : iter 18 396234514 = iter 18 3566110625 := by
  decide +kernel
/-- Cell 8 at j = 2687: u = 419 + 2687*512 = 1376163, B = 792669970, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 792669970 = 1 ∧ iter 174 7134029729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792669970 ↔ P 7134029729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 15889223. -/
theorem cell8_meet : iter 31 792669970 = iter 31 7134029729 := by
  decide +kernel
/-- Cell 9 at j = 2687: u = 675 + 2687*1024 = 2752163, B = 1585245970, arrivals 194/221. -/
theorem cell9_arrivals :
    iter 194 1585245970 = 1 ∧ iter 221 14267213729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1585245970 ↔ P 14267213729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1585245970 ≠ iter k 14267213729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2687: u = 163 + 2687*2048 = 5503139, B = 3169808146, arrivals 119/222. -/
theorem cell10_arrivals :
    iter 119 3169808146 = 1 ∧ iter 222 28528273313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3169808146 ↔ P 28528273313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3169808146 ≠ iter k 28528273313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2687: u = 1187 + 2687*4096 = 11007139, B = 6340112146, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 6340112146 = 1 ∧ iter 120 57061009313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6340112146 ↔ P 57061009313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 3180809. -/
theorem cell11_meet : iter 49 6340112146 = iter 49 57061009313 := by
  decide +kernel
/-- Cell 12 at j = 2687: u = 7331 + 2687*8192 = 22019235, B = 12683079442, arrivals 124/224. -/
theorem cell12_arrivals :
    iter 124 12683079442 = 1 ∧ iter 224 114147714977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12683079442 ↔ P 114147714977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12683079442 = iter 223 114147714977 := by
  decide +kernel
/-- Cell 13 at j = 2687: u = 3235 + 2687*16384 = 44027043, B = 25359576850, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 25359576850 = 1 ∧ iter 152 228236191649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25359576850 ↔ P 228236191649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 1721459. -/
theorem cell13_meet : iter 82 25359576850 = iter 82 228236191649 := by
  decide +kernel
/-- Cell 14 at j = 2687: u = 11427 + 2687*32768 = 88059043, B = 50722008850, arrivals 123/291. -/
theorem cell14_arrivals :
    iter 123 50722008850 = 1 ∧ iter 291 456498079649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50722008850 ↔ P 456498079649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 290, value 2. -/
theorem cell14_meet : iter 290 50722008850 = iter 290 456498079649 := by
  decide +kernel
/-- Cell 16 at j = 2687: u = 27811 + 2687*131072 = 352218275, B = 202877726482, arrivals 155/163. -/
theorem cell16_arrivals :
    iter 155 202877726482 = 1 ∧ iter 163 1825899538337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202877726482 ↔ P 1825899538337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 202877726482 = iter 162 1825899538337 := by
  decide +kernel
/-- Cell 17 at j = 2687: u = 224419 + 2687*262144 = 704605347, B = 405852679954, arrivals 183/202. -/
theorem cell17_arrivals :
    iter 183 405852679954 = 1 ∧ iter 202 3652674119585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405852679954 ↔ P 3652674119585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 405852679954 ≠ iter k 3652674119585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2687: u = 93347 + 2687*524288 = 1408855203, B = 811500597010, arrivals 238/127. -/
theorem cell18_arrivals :
    iter 238 811500597010 = 1 ∧ iter 127 7303505373089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811500597010 ↔ P 7303505373089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 811500597010 ≠ iter k 7303505373089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2687: u = 409824419 + 2687*452984832 = 1217580068003, B = 701326119169810, arrivals 208/254. -/
theorem cell28_arrivals :
    iter 208 701326119169810 = 1 ∧ iter 254 6311935072528289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701326119169810 ↔ P 6311935072528289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 701326119169810 = iter 253 6311935072528289 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2687: [1, 3, 4, 5, 6, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6191506 ≠ iter k 55723553 ∧
    iter k 24769810 ≠ iter k 222928289 ∧
    iter k 49537810 ≠ iter k 445840289 ∧
    iter k 99055378 ≠ iter k 891498401 ∧
    iter k 198164242 ≠ iter k 1783478177 ∧
    iter k 1585245970 ≠ iter k 14267213729 ∧
    iter k 3169808146 ≠ iter k 28528273313 ∧
    iter k 405852679954 ≠ iter k 3652674119585 ∧
    iter k 811500597010 ≠ iter k 7303505373089 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2687
