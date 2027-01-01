set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1968.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1968, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1968 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1968.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1968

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










/-- Cell 0 at j = 1968: u = 0 + 1968*2 = 3936, B = 2267218, arrivals 88/126. -/
theorem cell0_arrivals :
    iter 88 2267218 = 1 ∧ iter 126 20404961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2267218 ↔ P 20404961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2267218 = iter 125 20404961 := by
  decide +kernel
/-- Cell 1 at j = 1968: u = 1 + 1968*4 = 7873, B = 4534930, arrivals 89/230. -/
theorem cell1_arrivals :
    iter 89 4534930 = 1 ∧ iter 230 40814369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4534930 ↔ P 40814369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4534930 ≠ iter k 40814369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1968: u = 7 + 1968*8 = 15751, B = 9072658, arrivals 166/212. -/
theorem cell2_arrivals :
    iter 166 9072658 = 1 ∧ iter 212 81653921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9072658 ↔ P 81653921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 211, value 2. -/
theorem cell2_meet : iter 211 9072658 = iter 211 81653921 := by
  decide +kernel
/-- Cell 3 at j = 1968: u = 11 + 1968*16 = 31499, B = 18143506, arrivals 213/167. -/
theorem cell3_arrivals :
    iter 213 18143506 = 1 ∧ iter 167 163291553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18143506 ↔ P 163291553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 212, value 2. -/
theorem cell3_meet : iter 212 18143506 = iter 212 163291553 := by
  decide +kernel
/-- Cell 4 at j = 1968: u = 19 + 1968*32 = 62995, B = 36285202, arrivals 95/168. -/
theorem cell4_arrivals :
    iter 95 36285202 = 1 ∧ iter 168 326566817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36285202 ↔ P 326566817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36285202 ≠ iter k 326566817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1968: u = 3 + 1968*64 = 125955, B = 72550162, arrivals 93/69. -/
theorem cell5_arrivals :
    iter 93 72550162 = 1 ∧ iter 69 652951457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72550162 ↔ P 652951457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 92, value 2. -/
theorem cell5_meet : iter 92 72550162 = iter 92 652951457 := by
  decide +kernel
/-- Cell 6 at j = 1968: u = 99 + 1968*128 = 252003, B = 145153810, arrivals 216/216. -/
theorem cell6_arrivals :
    iter 216 145153810 = 1 ∧ iter 216 1306384289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145153810 ↔ P 1306384289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 9195887. -/
theorem cell6_meet : iter 23 145153810 = iter 23 1306384289 := by
  decide +kernel
/-- Cell 7 at j = 1968: u = 35 + 1968*256 = 503843, B = 290213650, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 290213650 = 1 ∧ iter 144 2611922849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290213650 ↔ P 2611922849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29054135. -/
theorem cell7_meet : iter 16 290213650 = iter 16 2611922849 := by
  decide +kernel
/-- Cell 8 at j = 1968: u = 419 + 1968*512 = 1008035, B = 580628242, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 580628242 = 1 ∧ iter 172 5225654177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580628242 ↔ P 5225654177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 43596290. -/
theorem cell8_meet : iter 18 580628242 = iter 18 5225654177 := by
  decide +kernel
/-- Cell 9 at j = 1968: u = 675 + 1968*1024 = 2015907, B = 1161162514, arrivals 97/173. -/
theorem cell9_arrivals :
    iter 97 1161162514 = 1 ∧ iter 173 10450462625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161162514 ↔ P 10450462625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1161162514 = iter 172 10450462625 := by
  decide +kernel
/-- Cell 10 at j = 1968: u = 163 + 1968*2048 = 4030627, B = 2321641234, arrivals 98/193. -/
theorem cell10_arrivals :
    iter 98 2321641234 = 1 ∧ iter 193 20894771105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2321641234 ↔ P 20894771105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2321641234 ≠ iter k 20894771105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1968: u = 1187 + 1968*4096 = 8062115, B = 4643778322, arrivals 137/259. -/
theorem cell11_arrivals :
    iter 137 4643778322 = 1 ∧ iter 259 41794004897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4643778322 ↔ P 41794004897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 258, value 2. -/
theorem cell11_meet : iter 258 4643778322 = iter 258 41794004897 := by
  decide +kernel
/-- Cell 12 at j = 1968: u = 7331 + 1968*8192 = 16129187, B = 9290411794, arrivals 103/184. -/
theorem cell12_arrivals :
    iter 103 9290411794 = 1 ∧ iter 184 83613706145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9290411794 ↔ P 83613706145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9290411794 ≠ iter k 83613706145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1968: u = 3235 + 1968*16384 = 32246947, B = 18574241554, arrivals 261/261. -/
theorem cell13_arrivals :
    iter 261 18574241554 = 1 ∧ iter 261 167168173985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18574241554 ↔ P 167168173985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 37274465. -/
theorem cell13_meet : iter 47 18574241554 = iter 47 167168173985 := by
  decide +kernel
/-- Cell 14 at j = 1968: u = 11427 + 1968*32768 = 64498851, B = 37151338258, arrivals 224/224. -/
theorem cell14_arrivals :
    iter 224 37151338258 = 1 ∧ iter 224 334362044321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37151338258 ↔ P 334362044321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 124117616. -/
theorem cell14_meet : iter 32 37151338258 = iter 32 334362044321 := by
  decide +kernel
/-- Cell 16 at j = 1968: u = 27811 + 1968*131072 = 257977507, B = 148595044114, arrivals 153/191. -/
theorem cell16_arrivals :
    iter 153 148595044114 = 1 ∧ iter 191 1337355397025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148595044114 ↔ P 1337355397025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 148595044114 = iter 190 1337355397025 := by
  decide +kernel
/-- Cell 17 at j = 1968: u = 224419 + 1968*262144 = 516123811, B = 297287315218, arrivals 246/246. -/
theorem cell17_arrivals :
    iter 246 297287315218 = 1 ∧ iter 246 2675585836961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297287315218 ↔ P 2675585836961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 89, value 38311319. -/
theorem cell17_meet : iter 89 297287315218 = iter 89 2675585836961 := by
  decide +kernel
/-- Cell 18 at j = 1968: u = 93347 + 1968*524288 = 1031892131, B = 594369867538, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 594369867538 = 1 ∧ iter 144 5349328807841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594369867538 ↔ P 5349328807841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 7362785. -/
theorem cell18_meet : iter 48 594369867538 = iter 48 5349328807841 := by
  decide +kernel
/-- Cell 28 at j = 1968: u = 409824419 + 1968*452984832 = 891883973795, B = 513725168906002, arrivals 309/309. -/
theorem cell28_arrivals :
    iter 309 513725168906002 = 1 ∧ iter 309 4623526520154017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513725168906002 ↔ P 4623526520154017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 152731067717. -/
theorem cell28_meet : iter 45 513725168906002 = iter 45 4623526520154017 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1968: [1, 4, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4534930 ≠ iter k 40814369 ∧
    iter k 36285202 ≠ iter k 326566817 ∧
    iter k 2321641234 ≠ iter k 20894771105 ∧
    iter k 9290411794 ≠ iter k 83613706145 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1968
