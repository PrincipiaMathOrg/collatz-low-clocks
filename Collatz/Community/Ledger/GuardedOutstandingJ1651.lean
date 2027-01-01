set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1651.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1651, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1651 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1651.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1651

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










/-- Cell 0 at j = 1651: u = 0 + 1651*2 = 3302, B = 1902034, arrivals 132/70. -/
theorem cell0_arrivals :
    iter 132 1902034 = 1 ∧ iter 70 17118305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1902034 ↔ P 17118305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 1902034 = iter 131 17118305 := by
  decide +kernel
/-- Cell 1 at j = 1651: u = 1 + 1651*4 = 6605, B = 3804562, arrivals 57/171. -/
theorem cell1_arrivals :
    iter 57 3804562 = 1 ∧ iter 171 34241057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3804562 ↔ P 34241057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 170, value 2. -/
theorem cell1_meet : iter 170 3804562 = iter 170 34241057 := by
  decide +kernel
/-- Cell 2 at j = 1651: u = 7 + 1651*8 = 13215, B = 7611922, arrivals 72/161. -/
theorem cell2_arrivals :
    iter 72 7611922 = 1 ∧ iter 161 68507297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7611922 ↔ P 68507297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7611922 ≠ iter k 68507297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1651: u = 11 + 1651*16 = 26427, B = 15222034, arrivals 105/143. -/
theorem cell3_arrivals :
    iter 105 15222034 = 1 ∧ iter 143 136998305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15222034 ↔ P 136998305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 15222034 = iter 142 136998305 := by
  decide +kernel
/-- Cell 4 at j = 1651: u = 19 + 1651*32 = 52851, B = 30442258, arrivals 247/163. -/
theorem cell4_arrivals :
    iter 247 30442258 = 1 ∧ iter 163 273980321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30442258 ↔ P 273980321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 246, value 2. -/
theorem cell4_meet : iter 246 30442258 = iter 246 273980321 := by
  decide +kernel
/-- Cell 5 at j = 1651: u = 3 + 1651*64 = 105667, B = 60864274, arrivals 91/145. -/
theorem cell5_arrivals :
    iter 91 60864274 = 1 ∧ iter 145 547778465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60864274 ↔ P 547778465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 60864274 = iter 144 547778465 := by
  decide +kernel
/-- Cell 6 at j = 1651: u = 99 + 1651*128 = 211427, B = 121782034, arrivals 108/108. -/
theorem cell6_arrivals :
    iter 108 121782034 = 1 ∧ iter 108 1096038305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121782034 ↔ P 1096038305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 5786417. -/
theorem cell6_meet : iter 25 121782034 = iter 25 1096038305 := by
  decide +kernel
/-- Cell 7 at j = 1651: u = 35 + 1651*256 = 422691, B = 243470098, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 243470098 = 1 ∧ iter 139 2191230881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243470098 ↔ P 2191230881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 82263944. -/
theorem cell7_meet : iter 19 243470098 = iter 19 2191230881 := by
  decide +kernel
/-- Cell 8 at j = 1651: u = 419 + 1651*512 = 845731, B = 487141138, arrivals 110/175. -/
theorem cell8_arrivals :
    iter 110 487141138 = 1 ∧ iter 175 4384270241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487141138 ↔ P 4384270241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 487141138 ≠ iter k 4384270241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1651: u = 675 + 1651*1024 = 1691299, B = 974188306, arrivals 95/206. -/
theorem cell9_arrivals :
    iter 95 974188306 = 1 ∧ iter 206 8767694753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974188306 ↔ P 8767694753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 974188306 ≠ iter k 8767694753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1651: u = 163 + 1651*2048 = 3381411, B = 1947692818, arrivals 177/142. -/
theorem cell10_arrivals :
    iter 177 1947692818 = 1 ∧ iter 142 17529235361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1947692818 ↔ P 17529235361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1947692818 ≠ iter k 17529235361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1651: u = 1187 + 1651*4096 = 6763683, B = 3895881490, arrivals 178/197. -/
theorem cell11_arrivals :
    iter 178 3895881490 = 1 ∧ iter 197 35062933409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3895881490 ↔ P 35062933409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3895881490 ≠ iter k 35062933409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1651: u = 7331 + 1651*8192 = 13532323, B = 7794618130, arrivals 255/190. -/
theorem cell12_arrivals :
    iter 255 7794618130 = 1 ∧ iter 190 70151563169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7794618130 ↔ P 70151563169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7794618130 ≠ iter k 70151563169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1651: u = 3235 + 1651*16384 = 27053219, B = 15582654226, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 15582654226 = 1 ∧ iter 145 140243888033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15582654226 ↔ P 140243888033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 3710378. -/
theorem cell13_meet : iter 58 15582654226 = iter 58 140243888033 := by
  decide +kernel
/-- Cell 14 at j = 1651: u = 11427 + 1651*32768 = 54111395, B = 31168163602, arrivals 116/154. -/
theorem cell14_arrivals :
    iter 116 31168163602 = 1 ∧ iter 154 280513472417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31168163602 ↔ P 280513472417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 31168163602 = iter 153 280513472417 := by
  decide +kernel
/-- Cell 16 at j = 1651: u = 27811 + 1651*131072 = 216427683, B = 124662345490, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 124662345490 = 1 ∧ iter 194 1121961109409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124662345490 ↔ P 1121961109409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 832960199. -/
theorem cell16_meet : iter 31 124662345490 = iter 31 1121961109409 := by
  decide +kernel
/-- Cell 17 at j = 1651: u = 224419 + 1651*262144 = 433024163, B = 249421917970, arrivals 260/184. -/
theorem cell17_arrivals :
    iter 260 249421917970 = 1 ∧ iter 184 2244797261729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249421917970 ↔ P 2244797261729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 259, value 2. -/
theorem cell17_meet : iter 259 249421917970 = iter 259 2244797261729 := by
  decide +kernel
/-- Cell 18 at j = 1651: u = 93347 + 1651*524288 = 865692835, B = 498639073042, arrivals 204/150. -/
theorem cell18_arrivals :
    iter 204 498639073042 = 1 ∧ iter 150 4487751657377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498639073042 ↔ P 4487751657377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 498639073042 = iter 203 4487751657377 := by
  decide +kernel
/-- Cell 28 at j = 1651: u = 409824419 + 1651*452984832 = 748287782051, B = 431013762461458, arrivals 190/304. -/
theorem cell28_arrivals :
    iter 190 431013762461458 = 1 ∧ iter 304 3879123862153121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431013762461458 ↔ P 3879123862153121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 303, value 2. -/
theorem cell28_meet : iter 303 431013762461458 = iter 303 3879123862153121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1651: [2, 8, 9, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7611922 ≠ iter k 68507297 ∧
    iter k 487141138 ≠ iter k 4384270241 ∧
    iter k 974188306 ≠ iter k 8767694753 ∧
    iter k 1947692818 ≠ iter k 17529235361 ∧
    iter k 3895881490 ≠ iter k 35062933409 ∧
    iter k 7794618130 ≠ iter k 70151563169 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1651
