set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1848.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1848, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1848 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1848.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1848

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










/-- Cell 0 at j = 1848: u = 0 + 1848*2 = 3696, B = 2128978, arrivals 102/67. -/
theorem cell0_arrivals :
    iter 102 2128978 = 1 ∧ iter 67 19160801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2128978 ↔ P 19160801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2128978 ≠ iter k 19160801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1848: u = 1 + 1848*4 = 7393, B = 4258450, arrivals 68/68. -/
theorem cell1_arrivals :
    iter 68 4258450 = 1 ∧ iter 68 38326049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4258450 ↔ P 38326049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 319745. -/
theorem cell1_meet : iter 18 4258450 = iter 18 38326049 := by
  decide +kernel
/-- Cell 2 at j = 1848: u = 7 + 1848*8 = 14791, B = 8519698, arrivals 69/139. -/
theorem cell2_arrivals :
    iter 69 8519698 = 1 ∧ iter 139 76677281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8519698 ↔ P 76677281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 8519698 = iter 138 76677281 := by
  decide +kernel
/-- Cell 3 at j = 1848: u = 11 + 1848*16 = 29579, B = 17037586, arrivals 159/132. -/
theorem cell3_arrivals :
    iter 159 17037586 = 1 ∧ iter 132 153338273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17037586 ↔ P 153338273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17037586 ≠ iter k 153338273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1848: u = 19 + 1848*32 = 59155, B = 34073362, arrivals 190/198. -/
theorem cell4_arrivals :
    iter 190 34073362 = 1 ∧ iter 198 306660257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34073362 ↔ P 306660257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 197, value 2. -/
theorem cell4_meet : iter 197 34073362 = iter 197 306660257 := by
  decide +kernel
/-- Cell 5 at j = 1848: u = 3 + 1848*64 = 118275, B = 68126482, arrivals 153/104. -/
theorem cell5_arrivals :
    iter 153 68126482 = 1 ∧ iter 104 613138337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68126482 ↔ P 613138337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68126482 ≠ iter k 613138337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1848: u = 99 + 1848*128 = 236643, B = 136306450, arrivals 162/135. -/
theorem cell6_arrivals :
    iter 162 136306450 = 1 ∧ iter 135 1226758049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136306450 ↔ P 1226758049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 136306450 ≠ iter k 1226758049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1848: u = 35 + 1848*256 = 473123, B = 272518930, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 272518930 = 1 ∧ iter 136 2452670369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272518930 ↔ P 2452670369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27282665. -/
theorem cell7_meet : iter 16 272518930 = iter 16 2452670369 := by
  decide +kernel
/-- Cell 8 at j = 1848: u = 419 + 1848*512 = 946595, B = 545238802, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 545238802 = 1 ∧ iter 164 4907149217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545238802 ↔ P 4907149217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 40939085. -/
theorem cell8_meet : iter 18 545238802 = iter 18 4907149217 := by
  decide +kernel
/-- Cell 9 at j = 1848: u = 675 + 1848*1024 = 1893027, B = 1090383634, arrivals 100/146. -/
theorem cell9_arrivals :
    iter 100 1090383634 = 1 ∧ iter 146 9813452705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090383634 ↔ P 9813452705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 145, value 2. -/
theorem cell9_meet : iter 145 1090383634 = iter 145 9813452705 := by
  decide +kernel
/-- Cell 10 at j = 1848: u = 163 + 1848*2048 = 3784867, B = 2180083474, arrivals 77/231. -/
theorem cell10_arrivals :
    iter 77 2180083474 = 1 ∧ iter 231 19620751265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2180083474 ↔ P 19620751265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 2180083474 = iter 230 19620751265 := by
  decide +kernel
/-- Cell 11 at j = 1848: u = 1187 + 1848*4096 = 7570595, B = 4360662802, arrivals 110/78. -/
theorem cell11_arrivals :
    iter 110 4360662802 = 1 ∧ iter 78 39245965217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4360662802 ↔ P 39245965217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 2. -/
theorem cell11_meet : iter 109 4360662802 = iter 109 39245965217 := by
  decide +kernel
/-- Cell 12 at j = 1848: u = 7331 + 1848*8192 = 15146147, B = 8724180754, arrivals 206/187. -/
theorem cell12_arrivals :
    iter 206 8724180754 = 1 ∧ iter 187 78517626785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8724180754 ↔ P 78517626785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8724180754 ≠ iter k 78517626785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1848: u = 3235 + 1848*16384 = 30280867, B = 17441779474, arrivals 115/161. -/
theorem cell13_arrivals :
    iter 115 17441779474 = 1 ∧ iter 161 156976015265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17441779474 ↔ P 156976015265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 17441779474 = iter 160 156976015265 := by
  decide +kernel
/-- Cell 14 at j = 1848: u = 11427 + 1848*32768 = 60566691, B = 34886414098, arrivals 105/170. -/
theorem cell14_arrivals :
    iter 105 34886414098 = 1 ∧ iter 170 313977726881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34886414098 ↔ P 313977726881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34886414098 ≠ iter k 313977726881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1848: u = 27811 + 1848*131072 = 242248867, B = 139535347474, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 139535347474 = 1 ∧ iter 115 1255818127265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139535347474 ↔ P 1255818127265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 116542199. -/
theorem cell16_meet : iter 34 139535347474 = iter 34 1255818127265 := by
  decide +kernel
/-- Cell 17 at j = 1848: u = 224419 + 1848*262144 = 484666531, B = 279167921938, arrivals 211/211. -/
theorem cell17_arrivals :
    iter 211 279167921938 = 1 ∧ iter 211 2512511297441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279167921938 ↔ P 2512511297441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 88, value 296102. -/
theorem cell17_meet : iter 88 279167921938 = iter 88 2512511297441 := by
  decide +kernel
/-- Cell 18 at j = 1848: u = 93347 + 1848*524288 = 968977571, B = 558131080978, arrivals 109/185. -/
theorem cell18_arrivals :
    iter 109 558131080978 = 1 ∧ iter 185 5023179728801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558131080978 ↔ P 5023179728801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 558131080978 = iter 184 5023179728801 := by
  decide +kernel
/-- Cell 28 at j = 1848: u = 409824419 + 1848*452984832 = 837525793955, B = 482414857318162, arrivals 217/393. -/
theorem cell28_arrivals :
    iter 217 482414857318162 = 1 ∧ iter 393 4341733715863457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482414857318162 ↔ P 4341733715863457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 392, value 2. -/
theorem cell28_meet : iter 392 482414857318162 = iter 392 4341733715863457 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1848: [0, 3, 5, 6, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2128978 ≠ iter k 19160801 ∧
    iter k 17037586 ≠ iter k 153338273 ∧
    iter k 68126482 ≠ iter k 613138337 ∧
    iter k 136306450 ≠ iter k 1226758049 ∧
    iter k 8724180754 ≠ iter k 78517626785 ∧
    iter k 34886414098 ≠ iter k 313977726881 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1848
