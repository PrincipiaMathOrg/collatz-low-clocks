set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 990.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 990, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 990 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 990.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ990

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










/-- Cell 0 at j = 990: u = 0 + 990*2 = 1980, B = 1140562, arrivals 60/60. -/
theorem cell0_arrivals :
    iter 60 1140562 = 1 ∧ iter 60 10265057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140562 ↔ P 10265057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 171278. -/
theorem cell0_meet : iter 17 1140562 = iter 17 10265057 := by
  decide +kernel
/-- Cell 1 at j = 990: u = 1 + 990*4 = 3961, B = 2281618, arrivals 107/183. -/
theorem cell1_arrivals :
    iter 107 2281618 = 1 ∧ iter 183 20534561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2281618 ↔ P 20534561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 2281618 = iter 182 20534561 := by
  decide +kernel
/-- Cell 2 at j = 990: u = 7 + 990*8 = 7927, B = 4566034, arrivals 46/111. -/
theorem cell2_arrivals :
    iter 46 4566034 = 1 ∧ iter 111 41094305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4566034 ↔ P 41094305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4566034 ≠ iter k 41094305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 990: u = 11 + 990*16 = 15851, B = 9130258, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 9130258 = 1 ∧ iter 174 82172321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9130258 ↔ P 82172321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 173. -/
theorem cell3_meet : iter 152 9130258 = iter 152 82172321 := by
  decide +kernel
/-- Cell 4 at j = 990: u = 19 + 990*32 = 31699, B = 18258706, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 18258706 = 1 ∧ iter 148 164328353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18258706 ↔ P 164328353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 1631. -/
theorem cell4_meet : iter 61 18258706 = iter 61 164328353 := by
  decide +kernel
/-- Cell 5 at j = 990: u = 3 + 990*64 = 63363, B = 36497170, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 36497170 = 1 ∧ iter 149 328474529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36497170 ↔ P 328474529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 56, value 3863. -/
theorem cell5_meet : iter 56 36497170 = iter 56 328474529 := by
  decide +kernel
/-- Cell 6 at j = 990: u = 99 + 990*128 = 126819, B = 73047826, arrivals 169/177. -/
theorem cell6_arrivals :
    iter 169 73047826 = 1 ∧ iter 177 657430433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73047826 ↔ P 657430433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 73047826 = iter 176 657430433 := by
  decide +kernel
/-- Cell 7 at j = 990: u = 35 + 990*256 = 253475, B = 146001682, arrivals 146/124. -/
theorem cell7_arrivals :
    iter 146 146001682 = 1 ∧ iter 124 1314015137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146001682 ↔ P 1314015137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 146001682 = iter 145 1314015137 := by
  decide +kernel
/-- Cell 8 at j = 990: u = 419 + 990*512 = 507299, B = 292204306, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 292204306 = 1 ∧ iter 79 2629838753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292204306 ↔ P 2629838753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 32910104. -/
theorem cell8_meet : iter 19 292204306 = iter 19 2629838753 := by
  decide +kernel
/-- Cell 9 at j = 990: u = 675 + 990*1024 = 1014435, B = 584314642, arrivals 118/180. -/
theorem cell9_arrivals :
    iter 118 584314642 = 1 ∧ iter 180 5258831777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584314642 ↔ P 5258831777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 584314642 = iter 179 5258831777 := by
  decide +kernel
/-- Cell 10 at j = 990: u = 163 + 990*2048 = 2027683, B = 1167945490, arrivals 219/116. -/
theorem cell10_arrivals :
    iter 219 1167945490 = 1 ∧ iter 116 10511509409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167945490 ↔ P 10511509409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1167945490 ≠ iter k 10511509409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 990: u = 1187 + 990*4096 = 4056227, B = 2336386834, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 2336386834 = 1 ∧ iter 117 21027481505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2336386834 ↔ P 21027481505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 4390625. -/
theorem cell11_meet : iter 36 2336386834 = iter 36 21027481505 := by
  decide +kernel
/-- Cell 12 at j = 990: u = 7331 + 990*8192 = 8117411, B = 4675628818, arrivals 194/156. -/
theorem cell12_arrivals :
    iter 194 4675628818 = 1 ∧ iter 156 42080659361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4675628818 ↔ P 42080659361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 4675628818 = iter 193 42080659361 := by
  decide +kernel
/-- Cell 13 at j = 990: u = 3235 + 990*16384 = 16223395, B = 9344675602, arrivals 103/103. -/
theorem cell13_arrivals :
    iter 103 9344675602 = 1 ∧ iter 103 84102080417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9344675602 ↔ P 84102080417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 42193649. -/
theorem cell13_meet : iter 49 9344675602 = iter 49 84102080417 := by
  decide +kernel
/-- Cell 14 at j = 990: u = 11427 + 990*32768 = 32451747, B = 18692206354, arrivals 158/139. -/
theorem cell14_arrivals :
    iter 158 18692206354 = 1 ∧ iter 139 168229857185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18692206354 ↔ P 168229857185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18692206354 ≠ iter k 168229857185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 990: u = 27811 + 990*131072 = 129789091, B = 74758516498, arrivals 255/155. -/
theorem cell16_arrivals :
    iter 255 74758516498 = 1 ∧ iter 155 672826648481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74758516498 ↔ P 672826648481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 254, value 2. -/
theorem cell16_meet : iter 254 74758516498 = iter 254 672826648481 := by
  decide +kernel
/-- Cell 17 at j = 990: u = 224419 + 990*262144 = 259746979, B = 149614259986, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 149614259986 = 1 ∧ iter 188 1346528339873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149614259986 ↔ P 1346528339873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 103, value 857891. -/
theorem cell17_meet : iter 103 149614259986 = iter 103 1346528339873 := by
  decide +kernel
/-- Cell 18 at j = 990: u = 93347 + 990*524288 = 519138467, B = 299023757074, arrivals 143/189. -/
theorem cell18_arrivals :
    iter 143 299023757074 = 1 ∧ iter 189 2691213813665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299023757074 ↔ P 2691213813665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 299023757074 = iter 188 2691213813665 := by
  decide +kernel
/-- Cell 28 at j = 990: u = 409824419 + 990*452984832 = 448864808099, B = 258546129465106, arrivals 186/194. -/
theorem cell28_arrivals :
    iter 186 258546129465106 = 1 ∧ iter 194 2326915165185953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258546129465106 ↔ P 2326915165185953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 258546129465106 = iter 193 2326915165185953 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 990: [2, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4566034 ≠ iter k 41094305 ∧
    iter k 1167945490 ≠ iter k 10511509409 ∧
    iter k 18692206354 ≠ iter k 168229857185 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ990
