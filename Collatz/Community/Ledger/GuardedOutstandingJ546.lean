set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 546.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 546, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 546 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 546.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ546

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










/-- Cell 0 at j = 546: u = 0 + 546*2 = 1092, B = 629074, arrivals 75/78. -/
theorem cell0_arrivals :
    iter 75 629074 = 1 ∧ iter 78 5661665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629074 ↔ P 5661665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 629074 ≠ iter k 5661665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 546: u = 1 + 546*4 = 2185, B = 1258642, arrivals 114/103. -/
theorem cell1_arrivals :
    iter 114 1258642 = 1 ∧ iter 103 11327777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258642 ↔ P 11327777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1258642 ≠ iter k 11327777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 546: u = 7 + 546*8 = 4375, B = 2520082, arrivals 77/156. -/
theorem cell2_arrivals :
    iter 77 2520082 = 1 ∧ iter 156 22680737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2520082 ↔ P 22680737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2520082 ≠ iter k 22680737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 546: u = 11 + 546*16 = 8747, B = 5038354, arrivals 181/181. -/
theorem cell3_arrivals :
    iter 181 5038354 = 1 ∧ iter 181 45345185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5038354 ↔ P 45345185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 851183. -/
theorem cell3_meet : iter 20 5038354 = iter 20 45345185 := by
  decide +kernel
/-- Cell 4 at j = 546: u = 19 + 546*32 = 17491, B = 10074898, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 10074898 = 1 ∧ iter 106 90674081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10074898 ↔ P 90674081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 344. -/
theorem cell4_meet : iter 83 10074898 = iter 83 90674081 := by
  decide +kernel
/-- Cell 5 at j = 546: u = 3 + 546*64 = 34947, B = 20129554, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 20129554 = 1 ∧ iter 107 181165985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20129554 ↔ P 181165985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 574517. -/
theorem cell5_meet : iter 40 20129554 = iter 40 181165985 := by
  decide +kernel
/-- Cell 6 at j = 546: u = 99 + 546*128 = 69987, B = 40312594, arrivals 108/111. -/
theorem cell6_arrivals :
    iter 108 40312594 = 1 ∧ iter 111 362813345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40312594 ↔ P 362813345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 40312594 ≠ iter k 362813345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 546: u = 35 + 546*256 = 139811, B = 80531218, arrivals 147/85. -/
theorem cell7_arrivals :
    iter 147 80531218 = 1 ∧ iter 85 724780961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80531218 ↔ P 724780961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 146, value 2. -/
theorem cell7_meet : iter 146 80531218 = iter 146 724780961 := by
  decide +kernel
/-- Cell 8 at j = 546: u = 419 + 546*512 = 279971, B = 161263378, arrivals 113/140. -/
theorem cell8_arrivals :
    iter 113 161263378 = 1 ∧ iter 140 1451370401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161263378 ↔ P 1451370401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 161263378 ≠ iter k 1451370401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 546: u = 675 + 546*1024 = 559779, B = 322432786, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 322432786 = 1 ∧ iter 168 2901895073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322432786 ↔ P 2901895073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 8617637. -/
theorem cell9_meet : iter 29 322432786 = iter 29 2901895073 := by
  decide +kernel
/-- Cell 10 at j = 546: u = 163 + 546*2048 = 1118371, B = 644181778, arrivals 88/150. -/
theorem cell10_arrivals :
    iter 88 644181778 = 1 ∧ iter 150 5797636001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644181778 ↔ P 5797636001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 644181778 = iter 149 5797636001 := by
  decide +kernel
/-- Cell 11 at j = 546: u = 1187 + 546*4096 = 2237603, B = 1288859410, arrivals 151/227. -/
theorem cell11_arrivals :
    iter 151 1288859410 = 1 ∧ iter 227 11599734689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1288859410 ↔ P 11599734689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 226, value 2. -/
theorem cell11_meet : iter 226 1288859410 = iter 226 11599734689 := by
  decide +kernel
/-- Cell 12 at j = 546: u = 7331 + 546*8192 = 4480163, B = 2580573970, arrivals 117/144. -/
theorem cell12_arrivals :
    iter 117 2580573970 = 1 ∧ iter 144 23225165729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2580573970 ↔ P 23225165729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2580573970 ≠ iter k 23225165729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 546: u = 3235 + 546*16384 = 8948899, B = 5154565906, arrivals 145/191. -/
theorem cell13_arrivals :
    iter 145 5154565906 = 1 ∧ iter 191 46391093153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5154565906 ↔ P 46391093153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 5154565906 = iter 190 46391093153 := by
  decide +kernel
/-- Cell 14 at j = 546: u = 11427 + 546*32768 = 17902755, B = 10311986962, arrivals 192/108. -/
theorem cell14_arrivals :
    iter 192 10311986962 = 1 ∧ iter 108 92807882657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10311986962 ↔ P 92807882657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 10311986962 = iter 191 92807882657 := by
  decide +kernel
/-- Cell 16 at j = 546: u = 27811 + 546*131072 = 71593123, B = 41237638930, arrivals 259/259. -/
theorem cell16_arrivals :
    iter 259 41237638930 = 1 ∧ iter 259 371138750369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41237638930 ↔ P 371138750369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 3422. -/
theorem cell16_meet : iter 163 41237638930 = iter 163 371138750369 := by
  decide +kernel
/-- Cell 17 at j = 546: u = 224419 + 546*262144 = 143355043, B = 82572504850, arrivals 119/157. -/
theorem cell17_arrivals :
    iter 119 82572504850 = 1 ∧ iter 157 743152543649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82572504850 ↔ P 743152543649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 82572504850 = iter 156 743152543649 := by
  decide +kernel
/-- Cell 18 at j = 546: u = 93347 + 546*524288 = 286354595, B = 164940246802, arrivals 158/215. -/
theorem cell18_arrivals :
    iter 158 164940246802 = 1 ∧ iter 215 1484462221217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164940246802 ↔ P 1484462221217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 164940246802 ≠ iter k 1484462221217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 546: u = 409824419 + 546*452984832 = 247739542691, B = 142697976590098, arrivals 258/247. -/
theorem cell28_arrivals :
    iter 258 142697976590098 = 1 ∧ iter 247 1284281789310881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142697976590098 ↔ P 1284281789310881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 142697976590098 ≠ iter k 1284281789310881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 546: [0, 1, 2, 6, 8, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 629074 ≠ iter k 5661665 ∧
    iter k 1258642 ≠ iter k 11327777 ∧
    iter k 2520082 ≠ iter k 22680737 ∧
    iter k 40312594 ≠ iter k 362813345 ∧
    iter k 161263378 ≠ iter k 1451370401 ∧
    iter k 2580573970 ≠ iter k 23225165729 ∧
    iter k 164940246802 ≠ iter k 1484462221217 ∧
    iter k 142697976590098 ≠ iter k 1284281789310881 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ546
