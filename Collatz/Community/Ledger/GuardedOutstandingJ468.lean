set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 468.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 468, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 468 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 468.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ468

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










/-- Cell 0 at j = 468: u = 0 + 468*2 = 936, B = 539218, arrivals 70/108. -/
theorem cell0_arrivals :
    iter 70 539218 = 1 ∧ iter 108 4852961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539218 ↔ P 4852961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 539218 = iter 107 4852961 := by
  decide +kernel
/-- Cell 1 at j = 468: u = 1 + 468*4 = 1873, B = 1078930, arrivals 109/79. -/
theorem cell1_arrivals :
    iter 109 1078930 = 1 ∧ iter 79 9710369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078930 ↔ P 9710369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 1078930 = iter 108 9710369 := by
  decide +kernel
/-- Cell 2 at j = 468: u = 7 + 468*8 = 3751, B = 2160658, arrivals 64/118. -/
theorem cell2_arrivals :
    iter 64 2160658 = 1 ∧ iter 118 19445921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2160658 ↔ P 19445921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 2160658 = iter 117 19445921 := by
  decide +kernel
/-- Cell 3 at j = 468: u = 11 + 468*16 = 7499, B = 4319506, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 4319506 = 1 ∧ iter 138 38875553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4319506 ↔ P 38875553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 1829. -/
theorem cell3_meet : iter 54 4319506 = iter 54 38875553 := by
  decide +kernel
/-- Cell 4 at j = 468: u = 19 + 468*32 = 14995, B = 8637202, arrivals 74/85. -/
theorem cell4_arrivals :
    iter 74 8637202 = 1 ∧ iter 85 77734817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8637202 ↔ P 77734817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8637202 ≠ iter k 77734817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 468: u = 3 + 468*64 = 29955, B = 17254162, arrivals 121/140. -/
theorem cell5_arrivals :
    iter 121 17254162 = 1 ∧ iter 140 155287457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17254162 ↔ P 155287457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17254162 ≠ iter k 155287457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 468: u = 99 + 468*128 = 60003, B = 34561810, arrivals 95/87. -/
theorem cell6_arrivals :
    iter 95 34561810 = 1 ∧ iter 87 311056289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34561810 ↔ P 311056289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 2. -/
theorem cell6_meet : iter 94 34561810 = iter 94 311056289 := by
  decide +kernel
/-- Cell 7 at j = 468: u = 35 + 468*256 = 119843, B = 69029650, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 69029650 = 1 ∧ iter 85 621266849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69029650 ↔ P 621266849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6910760. -/
theorem cell7_meet : iter 16 69029650 = iter 16 621266849 := by
  decide +kernel
/-- Cell 8 at j = 468: u = 419 + 468*512 = 240035, B = 138260242, arrivals 162/138. -/
theorem cell8_arrivals :
    iter 162 138260242 = 1 ∧ iter 138 1244342177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138260242 ↔ P 1244342177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 138260242 = iter 161 1244342177 := by
  decide +kernel
/-- Cell 9 at j = 468: u = 675 + 468*1024 = 479907, B = 276426514, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 276426514 = 1 ∧ iter 155 2487838625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276426514 ↔ P 2487838625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 75, value 88958. -/
theorem cell9_meet : iter 75 276426514 = iter 75 2487838625 := by
  decide +kernel
/-- Cell 10 at j = 468: u = 163 + 468*2048 = 958627, B = 552169234, arrivals 145/164. -/
theorem cell10_arrivals :
    iter 145 552169234 = 1 ∧ iter 164 4969523105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552169234 ↔ P 4969523105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 552169234 ≠ iter k 4969523105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 468: u = 1187 + 468*4096 = 1918115, B = 1104834322, arrivals 165/89. -/
theorem cell11_arrivals :
    iter 165 1104834322 = 1 ∧ iter 89 9943508897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104834322 ↔ P 9943508897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 1104834322 = iter 164 9943508897 := by
  decide +kernel
/-- Cell 12 at j = 468: u = 7331 + 468*8192 = 3841187, B = 2212523794, arrivals 147/231. -/
theorem cell12_arrivals :
    iter 147 2212523794 = 1 ∧ iter 231 19912714145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2212523794 ↔ P 19912714145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 2212523794 = iter 230 19912714145 := by
  decide +kernel
/-- Cell 13 at j = 468: u = 3235 + 468*16384 = 7670947, B = 4418465554, arrivals 143/224. -/
theorem cell13_arrivals :
    iter 143 4418465554 = 1 ∧ iter 224 39766189985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4418465554 ↔ P 39766189985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4418465554 ≠ iter k 39766189985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 468: u = 11427 + 468*32768 = 15346851, B = 8839786258, arrivals 144/95. -/
theorem cell14_arrivals :
    iter 144 8839786258 = 1 ∧ iter 95 79558076321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8839786258 ↔ P 79558076321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8839786258 ≠ iter k 79558076321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 468: u = 27811 + 468*131072 = 61369507, B = 35348836114, arrivals 170/216. -/
theorem cell16_arrivals :
    iter 170 35348836114 = 1 ∧ iter 216 318139525025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35348836114 ↔ P 318139525025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 215, value 2. -/
theorem cell16_meet : iter 215 35348836114 = iter 215 318139525025 := by
  decide +kernel
/-- Cell 17 at j = 468: u = 224419 + 468*262144 = 122907811, B = 70794899218, arrivals 106/236. -/
theorem cell17_arrivals :
    iter 106 70794899218 = 1 ∧ iter 236 637154092961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70794899218 ↔ P 637154092961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 70794899218 = iter 235 637154092961 := by
  decide +kernel
/-- Cell 18 at j = 468: u = 93347 + 468*524288 = 245460131, B = 141385035538, arrivals 191/172. -/
theorem cell18_arrivals :
    iter 191 141385035538 = 1 ∧ iter 172 1272465319841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141385035538 ↔ P 1272465319841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 141385035538 ≠ iter k 1272465319841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 468: u = 409824419 + 468*452984832 = 212406725795, B = 122346274058002, arrivals 223/223. -/
theorem cell28_arrivals :
    iter 223 122346274058002 = 1 ∧ iter 223 1101116466522017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122346274058002 ↔ P 1101116466522017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 157, value 296966. -/
theorem cell28_meet : iter 157 122346274058002 = iter 157 1101116466522017 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 468: [4, 5, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8637202 ≠ iter k 77734817 ∧
    iter k 17254162 ≠ iter k 155287457 ∧
    iter k 552169234 ≠ iter k 4969523105 ∧
    iter k 4418465554 ≠ iter k 39766189985 ∧
    iter k 8839786258 ≠ iter k 79558076321 ∧
    iter k 141385035538 ≠ iter k 1272465319841 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ468
