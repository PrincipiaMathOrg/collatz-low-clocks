set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 186.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 186, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 186 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 186.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ186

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










/-- Cell 0 at j = 186: u = 0 + 186*2 = 372, B = 214354, arrivals 159/121. -/
theorem cell0_arrivals :
    iter 159 214354 = 1 ∧ iter 121 1929185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214354 ↔ P 1929185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 214354 = iter 158 1929185 := by
  decide +kernel
/-- Cell 1 at j = 186: u = 1 + 186*4 = 745, B = 429202, arrivals 68/68. -/
theorem cell1_arrivals :
    iter 68 429202 = 1 ∧ iter 68 3862817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429202 ↔ P 3862817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 18128. -/
theorem cell1_meet : iter 22 429202 = iter 22 3862817 := by
  decide +kernel
/-- Cell 2 at j = 186: u = 7 + 186*8 = 1495, B = 861202, arrivals 42/104. -/
theorem cell2_arrivals :
    iter 42 861202 = 1 ∧ iter 104 7750817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861202 ↔ P 7750817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 861202 = iter 103 7750817 := by
  decide +kernel
/-- Cell 3 at j = 186: u = 11 + 186*16 = 2987, B = 1720594, arrivals 124/143. -/
theorem cell3_arrivals :
    iter 124 1720594 = 1 ∧ iter 143 15485345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1720594 ↔ P 15485345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1720594 ≠ iter k 15485345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 186: u = 19 + 186*32 = 5971, B = 3439378, arrivals 71/87. -/
theorem cell4_arrivals :
    iter 71 3439378 = 1 ∧ iter 87 30954401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3439378 ↔ P 30954401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 86, value 2. -/
theorem cell4_meet : iter 86 3439378 = iter 86 30954401 := by
  decide +kernel
/-- Cell 5 at j = 186: u = 3 + 186*64 = 11907, B = 6858514, arrivals 145/88. -/
theorem cell5_arrivals :
    iter 145 6858514 = 1 ∧ iter 88 61726625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6858514 ↔ P 61726625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6858514 ≠ iter k 61726625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 186: u = 99 + 186*128 = 23907, B = 13770514, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 13770514 = 1 ∧ iter 92 123934625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13770514 ↔ P 123934625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 9937181. -/
theorem cell6_meet : iter 29 13770514 = iter 29 123934625 := by
  decide +kernel
/-- Cell 7 at j = 186: u = 35 + 186*256 = 47651, B = 27447058, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 27447058 = 1 ∧ iter 147 247023521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27447058 ↔ P 247023521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 3301094. -/
theorem cell7_meet : iter 30 27447058 = iter 30 247023521 := by
  decide +kernel
/-- Cell 8 at j = 186: u = 419 + 186*512 = 95651, B = 55095058, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 55095058 = 1 ∧ iter 186 495855521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55095058 ↔ P 495855521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 88553. -/
theorem cell8_meet : iter 60 55095058 = iter 60 495855521 := by
  decide +kernel
/-- Cell 9 at j = 186: u = 675 + 186*1024 = 191139, B = 110096146, arrivals 130/149. -/
theorem cell9_arrivals :
    iter 130 110096146 = 1 ∧ iter 149 990865313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110096146 ↔ P 990865313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 110096146 ≠ iter k 990865313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 186: u = 163 + 186*2048 = 381091, B = 219508498, arrivals 61/123. -/
theorem cell10_arrivals :
    iter 61 219508498 = 1 ∧ iter 123 1975576481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219508498 ↔ P 1975576481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 2. -/
theorem cell10_meet : iter 122 219508498 = iter 122 1975576481 := by
  decide +kernel
/-- Cell 11 at j = 186: u = 1187 + 186*4096 = 763043, B = 439512850, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 439512850 = 1 ∧ iter 143 3955615649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439512850 ↔ P 3955615649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 5220812. -/
theorem cell11_meet : iter 27 439512850 = iter 27 3955615649 := by
  decide +kernel
/-- Cell 12 at j = 186: u = 7331 + 186*8192 = 1531043, B = 881880850, arrivals 198/114. -/
theorem cell12_arrivals :
    iter 198 881880850 = 1 ∧ iter 114 7936927649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881880850 ↔ P 7936927649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 881880850 = iter 197 7936927649 := by
  decide +kernel
/-- Cell 13 at j = 186: u = 3235 + 186*16384 = 3050659, B = 1757179666, arrivals 164/134. -/
theorem cell13_arrivals :
    iter 164 1757179666 = 1 ∧ iter 134 15814616993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1757179666 ↔ P 15814616993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 1757179666 = iter 163 15814616993 := by
  decide +kernel
/-- Cell 14 at j = 186: u = 11427 + 186*32768 = 6106275, B = 3517214482, arrivals 173/276. -/
theorem cell14_arrivals :
    iter 173 3517214482 = 1 ∧ iter 276 31654930337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3517214482 ↔ P 31654930337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3517214482 ≠ iter k 31654930337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 186: u = 27811 + 186*131072 = 24407203, B = 14058549010, arrivals 175/194. -/
theorem cell16_arrivals :
    iter 175 14058549010 = 1 ∧ iter 194 126526941089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14058549010 ↔ P 126526941089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 14058549010 ≠ iter k 126526941089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 186: u = 224419 + 186*262144 = 48983203, B = 28214325010, arrivals 157/138. -/
theorem cell17_arrivals :
    iter 157 28214325010 = 1 ∧ iter 138 253928925089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28214325010 ↔ P 253928925089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 28214325010 ≠ iter k 253928925089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 186: u = 93347 + 186*524288 = 97610915, B = 56223887122, arrivals 139/139. -/
theorem cell18_arrivals :
    iter 139 56223887122 = 1 ∧ iter 139 506014984097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56223887122 ↔ P 506014984097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 25073138. -/
theorem cell18_meet : iter 46 56223887122 = iter 46 506014984097 := by
  decide +kernel
/-- Cell 28 at j = 186: u = 409824419 + 186*452984832 = 84665003171, B = 48767041826578, arrivals 209/247. -/
theorem cell28_arrivals :
    iter 209 48767041826578 = 1 ∧ iter 247 438903376439201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48767041826578 ↔ P 438903376439201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 48767041826578 = iter 246 438903376439201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 186: [3, 5, 9, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1720594 ≠ iter k 15485345 ∧
    iter k 6858514 ≠ iter k 61726625 ∧
    iter k 110096146 ≠ iter k 990865313 ∧
    iter k 3517214482 ≠ iter k 31654930337 ∧
    iter k 14058549010 ≠ iter k 126526941089 ∧
    iter k 28214325010 ≠ iter k 253928925089 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ186
