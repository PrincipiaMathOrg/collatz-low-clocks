set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2572.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2572, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2572 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2572.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2572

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










/-- Cell 0 at j = 2572: u = 0 + 2572*2 = 5144, B = 2963026, arrivals 120/185. -/
theorem cell0_arrivals :
    iter 120 2963026 = 1 ∧ iter 185 26667233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2963026 ↔ P 26667233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2963026 ≠ iter k 26667233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2572: u = 1 + 2572*4 = 10289, B = 5926546, arrivals 94/186. -/
theorem cell1_arrivals :
    iter 94 5926546 = 1 ∧ iter 186 53338913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5926546 ↔ P 53338913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 5926546 = iter 185 53338913 := by
  decide +kernel
/-- Cell 2 at j = 2572: u = 7 + 2572*8 = 20583, B = 11855890, arrivals 206/168. -/
theorem cell2_arrivals :
    iter 206 11855890 = 1 ∧ iter 168 106703009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11855890 ↔ P 106703009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 205, value 2. -/
theorem cell2_meet : iter 205 11855890 = iter 205 106703009 := by
  decide +kernel
/-- Cell 3 at j = 2572: u = 11 + 2572*16 = 41163, B = 23709970, arrivals 123/188. -/
theorem cell3_arrivals :
    iter 123 23709970 = 1 ∧ iter 188 213389729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23709970 ↔ P 213389729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23709970 ≠ iter k 213389729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2572: u = 19 + 2572*32 = 82323, B = 47418130, arrivals 132/189. -/
theorem cell4_arrivals :
    iter 132 47418130 = 1 ∧ iter 189 426763169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47418130 ↔ P 426763169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47418130 ≠ iter k 426763169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2572: u = 3 + 2572*64 = 164611, B = 94816018, arrivals 190/125. -/
theorem cell5_arrivals :
    iter 190 94816018 = 1 ∧ iter 125 853344161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94816018 ↔ P 853344161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94816018 ≠ iter k 853344161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2572: u = 99 + 2572*128 = 329315, B = 189685522, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 189685522 = 1 ∧ iter 102 1707169697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189685522 ↔ P 1707169697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 10681859. -/
theorem cell6_meet : iter 20 189685522 = iter 20 1707169697 := by
  decide +kernel
/-- Cell 7 at j = 2572: u = 35 + 2572*256 = 658467, B = 379277074, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 379277074 = 1 ∧ iter 192 3413493665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379277074 ↔ P 3413493665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37970534. -/
theorem cell7_meet : iter 16 379277074 = iter 16 3413493665 := by
  decide +kernel
/-- Cell 8 at j = 2572: u = 419 + 2572*512 = 1317283, B = 758755090, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 758755090 = 1 ∧ iter 120 6828795809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758755090 ↔ P 6828795809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 112790. -/
theorem cell8_meet : iter 46 758755090 = iter 46 6828795809 := by
  decide +kernel
/-- Cell 9 at j = 2572: u = 675 + 2572*1024 = 2634403, B = 1517416210, arrivals 194/129. -/
theorem cell9_arrivals :
    iter 194 1517416210 = 1 ∧ iter 129 13656745889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1517416210 ↔ P 13656745889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1517416210 ≠ iter k 13656745889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2572: u = 163 + 2572*2048 = 5267619, B = 3034148626, arrivals 106/233. -/
theorem cell10_arrivals :
    iter 106 3034148626 = 1 ∧ iter 233 27307337633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3034148626 ↔ P 27307337633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3034148626 ≠ iter k 27307337633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2572: u = 1187 + 2572*4096 = 10536099, B = 6068793106, arrivals 131/234. -/
theorem cell11_arrivals :
    iter 131 6068793106 = 1 ∧ iter 234 54619137953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6068793106 ↔ P 54619137953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6068793106 ≠ iter k 54619137953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2572: u = 7331 + 2572*8192 = 21077155, B = 12140441362, arrivals 159/216. -/
theorem cell12_arrivals :
    iter 159 12140441362 = 1 ∧ iter 216 109263972257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12140441362 ↔ P 109263972257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12140441362 ≠ iter k 109263972257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2572: u = 3235 + 2572*16384 = 42142883, B = 24274300690, arrivals 217/125. -/
theorem cell13_arrivals :
    iter 217 24274300690 = 1 ∧ iter 125 218468706209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24274300690 ↔ P 218468706209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24274300690 = iter 216 218468706209 := by
  decide +kernel
/-- Cell 14 at j = 2572: u = 11427 + 2572*32768 = 84290723, B = 48551456530, arrivals 199/199. -/
theorem cell14_arrivals :
    iter 199 48551456530 = 1 ∧ iter 199 436963108769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48551456530 ↔ P 436963108769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 584593301. -/
theorem cell14_meet : iter 46 48551456530 = iter 46 436963108769 := by
  decide +kernel
/-- Cell 16 at j = 2572: u = 27811 + 2572*131072 = 337144995, B = 194195517202, arrivals 201/166. -/
theorem cell16_arrivals :
    iter 201 194195517202 = 1 ∧ iter 166 1747759654817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194195517202 ↔ P 1747759654817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 194195517202 ≠ iter k 1747759654817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2572: u = 224419 + 2572*262144 = 674458787, B = 388488261394, arrivals 129/202. -/
theorem cell17_arrivals :
    iter 129 388488261394 = 1 ∧ iter 202 3496394352545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388488261394 ↔ P 3496394352545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 388488261394 ≠ iter k 3496394352545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2572: u = 93347 + 2572*524288 = 1348562083, B = 776771759890, arrivals 198/211. -/
theorem cell18_arrivals :
    iter 198 776771759890 = 1 ∧ iter 211 6990945839009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776771759890 ↔ P 6990945839009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 776771759890 ≠ iter k 6990945839009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2572: u = 409824419 + 2572*452984832 = 1165486812323, B = 671320403898130, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 671320403898130 = 1 ∧ iter 235 6041883635083169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671320403898130 ↔ P 6041883635083169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 112266172955. -/
theorem cell28_meet : iter 49 671320403898130 = iter 49 6041883635083169 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2572: [0, 3, 4, 5, 9, 10, 11, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2963026 ≠ iter k 26667233 ∧
    iter k 23709970 ≠ iter k 213389729 ∧
    iter k 47418130 ≠ iter k 426763169 ∧
    iter k 94816018 ≠ iter k 853344161 ∧
    iter k 1517416210 ≠ iter k 13656745889 ∧
    iter k 3034148626 ≠ iter k 27307337633 ∧
    iter k 6068793106 ≠ iter k 54619137953 ∧
    iter k 12140441362 ≠ iter k 109263972257 ∧
    iter k 194195517202 ≠ iter k 1747759654817 ∧
    iter k 388488261394 ≠ iter k 3496394352545 ∧
    iter k 776771759890 ≠ iter k 6990945839009 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2572
