set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 493.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 493, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 493 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 493.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ493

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










/-- Cell 0 at j = 493: u = 0 + 493*2 = 986, B = 568018, arrivals 97/116. -/
theorem cell0_arrivals :
    iter 97 568018 = 1 ∧ iter 116 5112161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568018 ↔ P 5112161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 568018 ≠ iter k 5112161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 493: u = 1 + 493*4 = 1973, B = 1136530, arrivals 117/163. -/
theorem cell1_arrivals :
    iter 117 1136530 = 1 ∧ iter 163 10228769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136530 ↔ P 10228769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 162, value 2. -/
theorem cell1_meet : iter 162 1136530 = iter 162 10228769 := by
  decide +kernel
/-- Cell 2 at j = 493: u = 7 + 493*8 = 3951, B = 2275858, arrivals 99/164. -/
theorem cell2_arrivals :
    iter 99 2275858 = 1 ∧ iter 164 20482721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2275858 ↔ P 20482721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2275858 ≠ iter k 20482721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 493: u = 11 + 493*16 = 7899, B = 4549906, arrivals 73/184. -/
theorem cell3_arrivals :
    iter 73 4549906 = 1 ∧ iter 184 40949153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4549906 ↔ P 40949153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4549906 ≠ iter k 40949153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 493: u = 19 + 493*32 = 15795, B = 9098002, arrivals 74/185. -/
theorem cell4_arrivals :
    iter 74 9098002 = 1 ∧ iter 185 81882017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9098002 ↔ P 81882017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9098002 ≠ iter k 81882017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 493: u = 3 + 493*64 = 31555, B = 18175762, arrivals 213/205. -/
theorem cell5_arrivals :
    iter 213 18175762 = 1 ∧ iter 205 163581857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18175762 ↔ P 163581857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 212, value 2. -/
theorem cell5_meet : iter 212 18175762 = iter 212 163581857 := by
  decide +kernel
/-- Cell 6 at j = 493: u = 99 + 493*128 = 63203, B = 36405010, arrivals 149/141. -/
theorem cell6_arrivals :
    iter 149 36405010 = 1 ∧ iter 141 327645089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36405010 ↔ P 327645089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 36405010 = iter 148 327645089 := by
  decide +kernel
/-- Cell 7 at j = 493: u = 35 + 493*256 = 126243, B = 72716050, arrivals 150/169. -/
theorem cell7_arrivals :
    iter 150 72716050 = 1 ∧ iter 169 654444449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72716050 ↔ P 654444449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 72716050 ≠ iter k 654444449 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 493: u = 419 + 493*512 = 252835, B = 145633042, arrivals 78/94. -/
theorem cell8_arrivals :
    iter 78 145633042 = 1 ∧ iter 94 1310697377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145633042 ↔ P 1310697377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 93, value 2. -/
theorem cell8_meet : iter 93 145633042 = iter 93 1310697377 := by
  decide +kernel
/-- Cell 9 at j = 493: u = 675 + 493*1024 = 505507, B = 291172114, arrivals 87/190. -/
theorem cell9_arrivals :
    iter 87 291172114 = 1 ∧ iter 190 2620549025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291172114 ↔ P 2620549025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 291172114 ≠ iter k 2620549025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 493: u = 163 + 493*2048 = 1009827, B = 581660434, arrivals 99/134. -/
theorem cell10_arrivals :
    iter 99 581660434 = 1 ∧ iter 134 5234943905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581660434 ↔ P 5234943905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 581660434 ≠ iter k 5234943905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 493: u = 1187 + 493*4096 = 2020515, B = 1163816722, arrivals 173/127. -/
theorem cell11_arrivals :
    iter 173 1163816722 = 1 ∧ iter 127 10474350497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163816722 ↔ P 10474350497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 1163816722 = iter 172 10474350497 := by
  decide +kernel
/-- Cell 12 at j = 493: u = 7331 + 493*8192 = 4045987, B = 2330488594, arrivals 109/239. -/
theorem cell12_arrivals :
    iter 109 2330488594 = 1 ∧ iter 239 20974397345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2330488594 ↔ P 20974397345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 238, value 2. -/
theorem cell12_meet : iter 238 2330488594 = iter 238 20974397345 := by
  decide +kernel
/-- Cell 13 at j = 493: u = 3235 + 493*16384 = 8080547, B = 4654395154, arrivals 156/102. -/
theorem cell13_arrivals :
    iter 156 4654395154 = 1 ∧ iter 102 41889556385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4654395154 ↔ P 41889556385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 155, value 2. -/
theorem cell13_meet : iter 155 4654395154 = iter 155 41889556385 := by
  decide +kernel
/-- Cell 14 at j = 493: u = 11427 + 493*32768 = 16166051, B = 9311645458, arrivals 176/236. -/
theorem cell14_arrivals :
    iter 176 9311645458 = 1 ∧ iter 236 83804809121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9311645458 ↔ P 83804809121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 9311645458 = iter 235 83804809121 := by
  decide +kernel
/-- Cell 16 at j = 493: u = 27811 + 493*131072 = 64646307, B = 37236272914, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 37236272914 = 1 ∧ iter 178 335126456225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37236272914 ↔ P 335126456225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 1845065. -/
theorem cell16_meet : iter 46 37236272914 = iter 46 335126456225 := by
  decide +kernel
/-- Cell 17 at j = 493: u = 224419 + 493*262144 = 129461411, B = 74569772818, arrivals 103/114. -/
theorem cell17_arrivals :
    iter 103 74569772818 = 1 ∧ iter 114 671127955361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74569772818 ↔ P 671127955361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 74569772818 ≠ iter k 671127955361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 493: u = 93347 + 493*524288 = 258567331, B = 148934782738, arrivals 107/226. -/
theorem cell18_arrivals :
    iter 107 148934782738 = 1 ∧ iter 226 1340413044641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148934782738 ↔ P 1340413044641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 148934782738 ≠ iter k 1340413044641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 493: u = 409824419 + 493*452984832 = 223731346595, B = 128869255638802, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 128869255638802 = 1 ∧ iter 161 1159823300749217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128869255638802 ↔ P 1159823300749217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 126, value 64217. -/
theorem cell28_meet : iter 126 128869255638802 = iter 126 1159823300749217 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 493: [0, 2, 3, 4, 7, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 568018 ≠ iter k 5112161 ∧
    iter k 2275858 ≠ iter k 20482721 ∧
    iter k 4549906 ≠ iter k 40949153 ∧
    iter k 9098002 ≠ iter k 81882017 ∧
    iter k 72716050 ≠ iter k 654444449 ∧
    iter k 291172114 ≠ iter k 2620549025 ∧
    iter k 581660434 ≠ iter k 5234943905 ∧
    iter k 74569772818 ≠ iter k 671127955361 ∧
    iter k 148934782738 ≠ iter k 1340413044641 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ493
