set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 773.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 773, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 773 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 773.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ773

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










/-- Cell 0 at j = 773: u = 0 + 773*2 = 1546, B = 890578, arrivals 85/66. -/
theorem cell0_arrivals :
    iter 85 890578 = 1 ∧ iter 66 8015201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890578 ↔ P 8015201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 890578 ≠ iter k 8015201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 773: u = 1 + 773*4 = 3093, B = 1781650, arrivals 97/113. -/
theorem cell1_arrivals :
    iter 97 1781650 = 1 ∧ iter 113 16034849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1781650 ↔ P 16034849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1781650 = iter 112 16034849 := by
  decide +kernel
/-- Cell 2 at j = 773: u = 7 + 773*8 = 6191, B = 3566098, arrivals 125/106. -/
theorem cell2_arrivals :
    iter 125 3566098 = 1 ∧ iter 106 32094881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3566098 ↔ P 32094881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3566098 ≠ iter k 32094881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 773: u = 11 + 773*16 = 12379, B = 7130386, arrivals 99/126. -/
theorem cell3_arrivals :
    iter 99 7130386 = 1 ∧ iter 126 64173473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7130386 ↔ P 64173473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7130386 ≠ iter k 64173473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 773: u = 19 + 773*32 = 24755, B = 14258962, arrivals 184/116. -/
theorem cell4_arrivals :
    iter 184 14258962 = 1 ∧ iter 116 128330657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14258962 ↔ P 128330657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 14258962 = iter 183 128330657 := by
  decide +kernel
/-- Cell 5 at j = 773: u = 3 + 773*64 = 49475, B = 28497682, arrivals 147/85. -/
theorem cell5_arrivals :
    iter 147 28497682 = 1 ∧ iter 85 256479137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28497682 ↔ P 256479137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 28497682 = iter 146 256479137 := by
  decide +kernel
/-- Cell 6 at j = 773: u = 99 + 773*128 = 99043, B = 57048850, arrivals 102/86. -/
theorem cell6_arrivals :
    iter 102 57048850 = 1 ∧ iter 86 513439649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57048850 ↔ P 513439649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 101, value 2. -/
theorem cell6_meet : iter 101 57048850 = iter 101 513439649 := by
  decide +kernel
/-- Cell 7 at j = 773: u = 35 + 773*256 = 197923, B = 114003730, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 114003730 = 1 ∧ iter 92 1026033569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114003730 ↔ P 1026033569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 58, value 27146. -/
theorem cell7_meet : iter 58 114003730 = iter 58 1026033569 := by
  decide +kernel
/-- Cell 8 at j = 773: u = 419 + 773*512 = 396195, B = 228208402, arrivals 88/131. -/
theorem cell8_arrivals :
    iter 88 228208402 = 1 ∧ iter 131 2053875617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228208402 ↔ P 2053875617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 228208402 ≠ iter k 2053875617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 773: u = 675 + 773*1024 = 792227, B = 456322834, arrivals 89/89. -/
theorem cell9_arrivals :
    iter 89 456322834 = 1 ∧ iter 89 4106905505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456322834 ↔ P 4106905505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 1715078. -/
theorem cell9_meet : iter 35 456322834 = iter 35 4106905505 := by
  decide +kernel
/-- Cell 10 at j = 773: u = 163 + 773*2048 = 1583267, B = 911961874, arrivals 198/152. -/
theorem cell10_arrivals :
    iter 198 911961874 = 1 ∧ iter 152 8207656865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911961874 ↔ P 8207656865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 911961874 = iter 197 8207656865 := by
  decide +kernel
/-- Cell 11 at j = 773: u = 1187 + 773*4096 = 3167395, B = 1824419602, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 1824419602 = 1 ∧ iter 91 16419776417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1824419602 ↔ P 16419776417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 4339217. -/
theorem cell11_meet : iter 42 1824419602 = iter 42 16419776417 := by
  decide +kernel
/-- Cell 12 at j = 773: u = 7331 + 773*8192 = 6339747, B = 3651694354, arrivals 200/173. -/
theorem cell12_arrivals :
    iter 200 3651694354 = 1 ∧ iter 173 32865249185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3651694354 ↔ P 32865249185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3651694354 ≠ iter k 32865249185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 773: u = 3235 + 773*16384 = 12668067, B = 7296806674, arrivals 93/93. -/
theorem cell13_arrivals :
    iter 93 7296806674 = 1 ∧ iter 93 65671260065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7296806674 ↔ P 65671260065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 1910. -/
theorem cell13_meet : iter 71 7296806674 = iter 71 65671260065 := by
  decide +kernel
/-- Cell 14 at j = 773: u = 11427 + 773*32768 = 25341091, B = 14596468498, arrivals 221/221. -/
theorem cell14_arrivals :
    iter 221 14596468498 = 1 ∧ iter 221 131368216481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14596468498 ↔ P 131368216481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 46288496. -/
theorem cell14_meet : iter 40 14596468498 = iter 40 131368216481 := by
  decide +kernel
/-- Cell 16 at j = 773: u = 27811 + 773*131072 = 101346467, B = 58375565074, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 58375565074 = 1 ∧ iter 128 525380085665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58375565074 ↔ P 525380085665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 122168. -/
theorem cell16_meet : iter 68 58375565074 = iter 68 525380085665 := by
  decide +kernel
/-- Cell 17 at j = 773: u = 224419 + 773*262144 = 202861731, B = 116848357138, arrivals 129/197. -/
theorem cell17_arrivals :
    iter 129 116848357138 = 1 ∧ iter 197 1051635214241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116848357138 ↔ P 1051635214241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 116848357138 = iter 196 1051635214241 := by
  decide +kernel
/-- Cell 18 at j = 773: u = 93347 + 773*524288 = 405367971, B = 233491951378, arrivals 252/187. -/
theorem cell18_arrivals :
    iter 252 233491951378 = 1 ∧ iter 187 2101427562401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233491951378 ↔ P 2101427562401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 233491951378 ≠ iter k 2101427562401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 773: u = 409824419 + 773*452984832 = 350567099555, B = 201926649343762, arrivals 127/127. -/
theorem cell28_arrivals :
    iter 127 201926649343762 = 1 ∧ iter 127 1817339844093857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201926649343762 ↔ P 1817339844093857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 1876031840. -/
theorem cell28_meet : iter 50 201926649343762 = iter 50 1817339844093857 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 773: [0, 2, 3, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 890578 ≠ iter k 8015201 ∧
    iter k 3566098 ≠ iter k 32094881 ∧
    iter k 7130386 ≠ iter k 64173473 ∧
    iter k 228208402 ≠ iter k 2053875617 ∧
    iter k 3651694354 ≠ iter k 32865249185 ∧
    iter k 233491951378 ≠ iter k 2101427562401 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ773
