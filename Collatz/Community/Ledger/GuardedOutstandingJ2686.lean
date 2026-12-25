set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2686.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2686, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2686 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2686.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2686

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










/-- Cell 0 at j = 2686: u = 0 + 2686*2 = 5372, B = 3094354, arrivals 71/71. -/
theorem cell0_arrivals :
    iter 71 3094354 = 1 ∧ iter 71 27849185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3094354 ↔ P 27849185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 73514. -/
theorem cell0_meet : iter 26 3094354 = iter 26 27849185 := by
  decide +kernel
/-- Cell 1 at j = 2686: u = 1 + 2686*4 = 10745, B = 6189202, arrivals 129/137. -/
theorem cell1_arrivals :
    iter 129 6189202 = 1 ∧ iter 137 55702817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6189202 ↔ P 55702817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6189202 = iter 136 55702817 := by
  decide +kernel
/-- Cell 2 at j = 2686: u = 7 + 2686*8 = 21495, B = 12381202, arrivals 130/214. -/
theorem cell2_arrivals :
    iter 130 12381202 = 1 ∧ iter 214 111430817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12381202 ↔ P 111430817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12381202 = iter 213 111430817 := by
  decide +kernel
/-- Cell 3 at j = 2686: u = 11 + 2686*16 = 42987, B = 24760594, arrivals 150/74. -/
theorem cell3_arrivals :
    iter 150 24760594 = 1 ∧ iter 74 222845345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24760594 ↔ P 222845345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 24760594 = iter 149 222845345 := by
  decide +kernel
/-- Cell 4 at j = 2686: u = 19 + 2686*32 = 85971, B = 49519378, arrivals 75/197. -/
theorem cell4_arrivals :
    iter 75 49519378 = 1 ∧ iter 197 445674401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49519378 ↔ P 445674401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 49519378 = iter 196 445674401 := by
  decide +kernel
/-- Cell 5 at j = 2686: u = 3 + 2686*64 = 171907, B = 99018514, arrivals 133/152. -/
theorem cell5_arrivals :
    iter 133 99018514 = 1 ∧ iter 152 891166625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99018514 ↔ P 891166625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99018514 ≠ iter k 891166625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2686: u = 99 + 2686*128 = 343907, B = 198090514, arrivals 153/218. -/
theorem cell6_arrivals :
    iter 153 198090514 = 1 ∧ iter 218 1782814625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198090514 ↔ P 1782814625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198090514 ≠ iter k 1782814625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2686: u = 35 + 2686*256 = 687651, B = 396087058, arrivals 162/154. -/
theorem cell7_arrivals :
    iter 162 396087058 = 1 ∧ iter 154 3564783521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396087058 ↔ P 3564783521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 396087058 = iter 161 3564783521 := by
  decide +kernel
/-- Cell 8 at j = 2686: u = 419 + 2686*512 = 1375651, B = 792375058, arrivals 220/220. -/
theorem cell8_arrivals :
    iter 220 792375058 = 1 ∧ iter 220 7131375521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792375058 ↔ P 7131375521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 89242850. -/
theorem cell8_meet : iter 19 792375058 = iter 19 7131375521 := by
  decide +kernel
/-- Cell 9 at j = 2686: u = 675 + 2686*1024 = 2751139, B = 1584656146, arrivals 202/202. -/
theorem cell9_arrivals :
    iter 202 1584656146 = 1 ∧ iter 202 14261905313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1584656146 ↔ P 14261905313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 12720242. -/
theorem cell9_meet : iter 45 1584656146 = iter 45 14261905313 := by
  decide +kernel
/-- Cell 10 at j = 2686: u = 163 + 2686*2048 = 5501091, B = 3168628498, arrivals 203/157. -/
theorem cell10_arrivals :
    iter 203 3168628498 = 1 ∧ iter 157 28517656481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3168628498 ↔ P 28517656481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3168628498 = iter 202 28517656481 := by
  decide +kernel
/-- Cell 11 at j = 2686: u = 1187 + 2686*4096 = 11003043, B = 6337752850, arrivals 147/204. -/
theorem cell11_arrivals :
    iter 147 6337752850 = 1 ∧ iter 204 57039775649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6337752850 ↔ P 57039775649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6337752850 ≠ iter k 57039775649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2686: u = 7331 + 2686*8192 = 22011043, B = 12678360850, arrivals 121/197. -/
theorem cell12_arrivals :
    iter 121 12678360850 = 1 ∧ iter 197 114105247649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12678360850 ↔ P 114105247649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 12678360850 = iter 196 114105247649 := by
  decide +kernel
/-- Cell 13 at j = 2686: u = 3235 + 2686*16384 = 44010659, B = 25350139666, arrivals 225/168. -/
theorem cell13_arrivals :
    iter 225 25350139666 = 1 ∧ iter 168 228151256993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25350139666 ↔ P 228151256993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25350139666 ≠ iter k 228151256993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2686: u = 11427 + 2686*32768 = 88026275, B = 50703134482, arrivals 161/123. -/
theorem cell14_arrivals :
    iter 161 50703134482 = 1 ∧ iter 123 456328210337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50703134482 ↔ P 456328210337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 50703134482 = iter 160 456328210337 := by
  decide +kernel
/-- Cell 16 at j = 2686: u = 27811 + 2686*131072 = 352087203, B = 202802229010, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 202802229010 = 1 ∧ iter 171 1825220061089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202802229010 ↔ P 1825220061089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 6140. -/
theorem cell16_meet : iter 128 202802229010 = iter 128 1825220061089 := by
  decide +kernel
/-- Cell 17 at j = 2686: u = 224419 + 2686*262144 = 704343203, B = 405701685010, arrivals 126/313. -/
theorem cell17_arrivals :
    iter 126 405701685010 = 1 ∧ iter 313 3651315165089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405701685010 ↔ P 3651315165089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 405701685010 ≠ iter k 3651315165089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2686: u = 93347 + 2686*524288 = 1408330915, B = 811198607122, arrivals 154/211. -/
theorem cell18_arrivals :
    iter 154 811198607122 = 1 ∧ iter 211 7300787464097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811198607122 ↔ P 7300787464097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 811198607122 ≠ iter k 7300787464097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2686: u = 409824419 + 2686*452984832 = 1217127083171, B = 701065199906578, arrivals 216/300. -/
theorem cell28_arrivals :
    iter 216 701065199906578 = 1 ∧ iter 300 6309586799159201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701065199906578 ↔ P 6309586799159201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 701065199906578 = iter 299 6309586799159201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2686: [5, 6, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 99018514 ≠ iter k 891166625 ∧
    iter k 198090514 ≠ iter k 1782814625 ∧
    iter k 6337752850 ≠ iter k 57039775649 ∧
    iter k 25350139666 ≠ iter k 228151256993 ∧
    iter k 405701685010 ≠ iter k 3651315165089 ∧
    iter k 811198607122 ≠ iter k 7300787464097 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2686
