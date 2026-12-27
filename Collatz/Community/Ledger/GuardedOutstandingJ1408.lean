set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1408.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1408, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1408 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1408.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1408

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










/-- Cell 0 at j = 1408: u = 0 + 1408*2 = 2816, B = 1622098, arrivals 97/154. -/
theorem cell0_arrivals :
    iter 97 1622098 = 1 ∧ iter 154 14598881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1622098 ↔ P 14598881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1622098 ≠ iter k 14598881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1408: u = 1 + 1408*4 = 5633, B = 3244690, arrivals 63/220. -/
theorem cell1_arrivals :
    iter 63 3244690 = 1 ∧ iter 220 29202209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3244690 ↔ P 29202209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3244690 ≠ iter k 29202209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1408: u = 7 + 1408*8 = 11271, B = 6492178, arrivals 80/137. -/
theorem cell2_arrivals :
    iter 80 6492178 = 1 ∧ iter 137 58429601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6492178 ↔ P 58429601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6492178 ≠ iter k 58429601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1408: u = 11 + 1408*16 = 22539, B = 12982546, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 12982546 = 1 ∧ iter 157 116842913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12982546 ↔ P 116842913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 234479. -/
theorem cell3_meet : iter 47 12982546 = iter 47 116842913 := by
  decide +kernel
/-- Cell 4 at j = 1408: u = 19 + 1408*32 = 45075, B = 25963282, arrivals 112/158. -/
theorem cell4_arrivals :
    iter 112 25963282 = 1 ∧ iter 158 233669537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25963282 ↔ P 233669537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 25963282 = iter 157 233669537 := by
  decide +kernel
/-- Cell 5 at j = 1408: u = 3 + 1408*64 = 90115, B = 51906322, arrivals 135/86. -/
theorem cell5_arrivals :
    iter 135 51906322 = 1 ∧ iter 86 467156897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51906322 ↔ P 467156897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 51906322 ≠ iter k 467156897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1408: u = 99 + 1408*128 = 180323, B = 103866130, arrivals 160/122. -/
theorem cell6_arrivals :
    iter 160 103866130 = 1 ∧ iter 122 934795169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103866130 ↔ P 934795169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 103866130 = iter 159 934795169 := by
  decide +kernel
/-- Cell 7 at j = 1408: u = 35 + 1408*256 = 360483, B = 207638290, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 207638290 = 1 ∧ iter 115 1868744609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207638290 ↔ P 1868744609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20787275. -/
theorem cell7_meet : iter 16 207638290 = iter 16 1868744609 := by
  decide +kernel
/-- Cell 8 at j = 1408: u = 419 + 1408*512 = 721315, B = 415477522, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 415477522 = 1 ∧ iter 162 3739297697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415477522 ↔ P 3739297697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 31196000. -/
theorem cell8_meet : iter 18 415477522 = iter 18 3739297697 := by
  decide +kernel
/-- Cell 9 at j = 1408: u = 675 + 1408*1024 = 1442467, B = 830861074, arrivals 144/155. -/
theorem cell9_arrivals :
    iter 144 830861074 = 1 ∧ iter 155 7477749665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830861074 ↔ P 7477749665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 830861074 ≠ iter k 7477749665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1408: u = 163 + 1408*2048 = 2883747, B = 1661038354, arrivals 56/194. -/
theorem cell10_arrivals :
    iter 56 1661038354 = 1 ∧ iter 194 14949345185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1661038354 ↔ P 14949345185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 1661038354 = iter 193 14949345185 := by
  decide +kernel
/-- Cell 11 at j = 1408: u = 1187 + 1408*4096 = 5768355, B = 3322572562, arrivals 92/165. -/
theorem cell11_arrivals :
    iter 92 3322572562 = 1 ∧ iter 165 29903153057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3322572562 ↔ P 29903153057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3322572562 ≠ iter k 29903153057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1408: u = 7331 + 1408*8192 = 11541667, B = 6648000274, arrivals 166/174. -/
theorem cell12_arrivals :
    iter 166 6648000274 = 1 ∧ iter 174 59832002465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6648000274 ↔ P 59832002465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 6648000274 = iter 173 59832002465 := by
  decide +kernel
/-- Cell 13 at j = 1408: u = 3235 + 1408*16384 = 23071907, B = 13289418514, arrivals 194/270. -/
theorem cell13_arrivals :
    iter 194 13289418514 = 1 ∧ iter 270 119604766625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13289418514 ↔ P 119604766625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 269, value 2. -/
theorem cell13_meet : iter 269 13289418514 = iter 269 119604766625 := by
  decide +kernel
/-- Cell 14 at j = 1408: u = 11427 + 1408*32768 = 46148771, B = 26581692178, arrivals 176/160. -/
theorem cell14_arrivals :
    iter 176 26581692178 = 1 ∧ iter 160 239235229601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26581692178 ↔ P 239235229601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 26581692178 = iter 175 239235229601 := by
  decide +kernel
/-- Cell 16 at j = 1408: u = 27811 + 1408*131072 = 184577187, B = 106316459794, arrivals 132/235. -/
theorem cell16_arrivals :
    iter 132 106316459794 = 1 ∧ iter 235 956848138145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106316459794 ↔ P 956848138145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 106316459794 ≠ iter k 956848138145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1408: u = 224419 + 1408*262144 = 369323171, B = 212730146578, arrivals 179/190. -/
theorem cell17_arrivals :
    iter 179 212730146578 = 1 ∧ iter 190 1914571319201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212730146578 ↔ P 1914571319201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 212730146578 ≠ iter k 1914571319201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1408: u = 93347 + 1408*524288 = 738290851, B = 425255530258, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 425255530258 = 1 ∧ iter 134 3827299772321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425255530258 ↔ P 3827299772321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 9902. -/
theorem cell18_meet : iter 84 425255530258 = iter 84 3827299772321 := by
  decide +kernel
/-- Cell 28 at j = 1408: u = 409824419 + 1408*452984832 = 638212467875, B = 367610381496082, arrivals 223/223. -/
theorem cell28_arrivals :
    iter 223 367610381496082 = 1 ∧ iter 223 3308493433464737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367610381496082 ↔ P 3308493433464737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 27695515907. -/
theorem cell28_meet : iter 66 367610381496082 = iter 66 3308493433464737 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1408: [0, 1, 2, 5, 9, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1622098 ≠ iter k 14598881 ∧
    iter k 3244690 ≠ iter k 29202209 ∧
    iter k 6492178 ≠ iter k 58429601 ∧
    iter k 51906322 ≠ iter k 467156897 ∧
    iter k 830861074 ≠ iter k 7477749665 ∧
    iter k 3322572562 ≠ iter k 29903153057 ∧
    iter k 106316459794 ≠ iter k 956848138145 ∧
    iter k 212730146578 ≠ iter k 1914571319201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1408
