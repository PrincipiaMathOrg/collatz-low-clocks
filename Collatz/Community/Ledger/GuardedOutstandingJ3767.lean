set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3767.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3767, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3767 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3767.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3767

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










/-- Cell 0 at j = 3767: u = 0 + 3767*2 = 7534, B = 4339666, arrivals 176/146. -/
theorem cell0_arrivals :
    iter 176 4339666 = 1 ∧ iter 146 39056993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4339666 ↔ P 39056993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4339666 = iter 175 39056993 := by
  decide +kernel
/-- Cell 1 at j = 3767: u = 1 + 3767*4 = 15069, B = 8679826, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8679826 = 1 ∧ iter 139 78118433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8679826 ↔ P 78118433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 173990. -/
theorem cell1_meet : iter 31 8679826 = iter 31 78118433 := by
  decide +kernel
/-- Cell 2 at j = 3767: u = 7 + 3767*8 = 30143, B = 17362450, arrivals 167/178. -/
theorem cell2_arrivals :
    iter 167 17362450 = 1 ∧ iter 178 156262049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17362450 ↔ P 156262049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17362450 ≠ iter k 156262049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3767: u = 11 + 3767*16 = 60283, B = 34723090, arrivals 225/149. -/
theorem cell3_arrivals :
    iter 225 34723090 = 1 ∧ iter 149 312507809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34723090 ↔ P 312507809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 34723090 = iter 224 312507809 := by
  decide +kernel
/-- Cell 4 at j = 3767: u = 19 + 3767*32 = 120563, B = 69444370, arrivals 169/169. -/
theorem cell4_arrivals :
    iter 169 69444370 = 1 ∧ iter 169 624999329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69444370 ↔ P 624999329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 26849. -/
theorem cell4_meet : iter 89 69444370 = iter 89 624999329 := by
  decide +kernel
/-- Cell 5 at j = 3767: u = 3 + 3767*64 = 241091, B = 138868498, arrivals 143/124. -/
theorem cell5_arrivals :
    iter 143 138868498 = 1 ∧ iter 124 1249816481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138868498 ↔ P 1249816481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138868498 ≠ iter k 1249816481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3767: u = 99 + 3767*128 = 482275, B = 277790482, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 277790482 = 1 ∧ iter 182 2500114337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277790482 ↔ P 2500114337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 5017187. -/
theorem cell6_meet : iter 47 277790482 = iter 47 2500114337 := by
  decide +kernel
/-- Cell 7 at j = 3767: u = 35 + 3767*256 = 964387, B = 555486994, arrivals 172/88. -/
theorem cell7_arrivals :
    iter 172 555486994 = 1 ∧ iter 88 4999382945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555486994 ↔ P 4999382945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 555486994 = iter 171 4999382945 := by
  decide +kernel
/-- Cell 8 at j = 3767: u = 419 + 3767*512 = 1929123, B = 1111174930, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1111174930 = 1 ∧ iter 127 10000574369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111174930 ↔ P 10000574369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 52796954. -/
theorem cell8_meet : iter 25 1111174930 = iter 25 10000574369 := by
  decide +kernel
/-- Cell 9 at j = 3767: u = 675 + 3767*1024 = 3858083, B = 2222255890, arrivals 212/58. -/
theorem cell9_arrivals :
    iter 212 2222255890 = 1 ∧ iter 58 20000303009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2222255890 ↔ P 20000303009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2222255890 = iter 211 20000303009 := by
  decide +kernel
/-- Cell 10 at j = 3767: u = 163 + 3767*2048 = 7714979, B = 4443827986, arrivals 156/186. -/
theorem cell10_arrivals :
    iter 156 4443827986 = 1 ∧ iter 186 39994451873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4443827986 ↔ P 39994451873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4443827986 = iter 185 39994451873 := by
  decide +kernel
/-- Cell 11 at j = 3767: u = 1187 + 3767*4096 = 15430819, B = 8888151826, arrivals 233/157. -/
theorem cell11_arrivals :
    iter 233 8888151826 = 1 ∧ iter 157 79993366433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8888151826 ↔ P 79993366433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 8888151826 = iter 232 79993366433 := by
  decide +kernel
/-- Cell 12 at j = 3767: u = 7331 + 3767*8192 = 30866595, B = 17779158802, arrivals 158/234. -/
theorem cell12_arrivals :
    iter 158 17779158802 = 1 ∧ iter 234 160012429217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17779158802 ↔ P 160012429217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 17779158802 = iter 233 160012429217 := by
  decide +kernel
/-- Cell 13 at j = 3767: u = 3235 + 3767*16384 = 61721763, B = 35551735570, arrivals 151/235. -/
theorem cell13_arrivals :
    iter 151 35551735570 = 1 ∧ iter 235 319965620129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35551735570 ↔ P 319965620129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 35551735570 = iter 234 319965620129 := by
  decide +kernel
/-- Cell 14 at j = 3767: u = 11427 + 3767*32768 = 123448483, B = 71106326290, arrivals 255/163. -/
theorem cell14_arrivals :
    iter 255 71106326290 = 1 ∧ iter 163 639956936609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71106326290 ↔ P 639956936609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 71106326290 = iter 254 639956936609 := by
  decide +kernel
/-- Cell 16 at j = 3767: u = 27811 + 3767*131072 = 493776035, B = 284414996242, arrivals 238/238. -/
theorem cell16_arrivals :
    iter 238 284414996242 = 1 ∧ iter 238 2559734966177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284414996242 ↔ P 2559734966177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 20135. -/
theorem cell16_meet : iter 103 284414996242 = iter 103 2559734966177 := by
  decide +kernel
/-- Cell 17 at j = 3767: u = 224419 + 3767*262144 = 987720867, B = 568927219474, arrivals 166/136. -/
theorem cell17_arrivals :
    iter 166 568927219474 = 1 ∧ iter 136 5120344975265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568927219474 ↔ P 5120344975265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 568927219474 = iter 165 5120344975265 := by
  decide +kernel
/-- Cell 18 at j = 3767: u = 93347 + 3767*524288 = 1975086243, B = 1137649676050, arrivals 240/183. -/
theorem cell18_arrivals :
    iter 240 1137649676050 = 1 ∧ iter 183 10238847084449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137649676050 ↔ P 10238847084449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1137649676050 ≠ iter k 10238847084449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3767: u = 409824419 + 3767*452984832 = 1706803686563, B = 983118923460370, arrivals 123/188. -/
theorem cell28_arrivals :
    iter 123 983118923460370 = 1 ∧ iter 188 8848070311143329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983118923460370 ↔ P 8848070311143329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 983118923460370 ≠ iter k 8848070311143329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3767: [2, 5, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17362450 ≠ iter k 156262049 ∧
    iter k 138868498 ≠ iter k 1249816481 ∧
    iter k 1137649676050 ≠ iter k 10238847084449 ∧
    iter k 983118923460370 ≠ iter k 8848070311143329 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3767
