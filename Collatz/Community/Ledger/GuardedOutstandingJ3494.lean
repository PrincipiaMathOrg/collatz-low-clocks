set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3494.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3494, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3494 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3494.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3494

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










/-- Cell 0 at j = 3494: u = 0 + 3494*2 = 6988, B = 4025170, arrivals 114/168. -/
theorem cell0_arrivals :
    iter 114 4025170 = 1 ∧ iter 168 36226529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4025170 ↔ P 36226529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4025170 = iter 167 36226529 := by
  decide +kernel
/-- Cell 1 at j = 3494: u = 1 + 3494*4 = 13977, B = 8050834, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 8050834 = 1 ∧ iter 123 72457505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8050834 ↔ P 72457505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 765065. -/
theorem cell1_meet : iter 24 8050834 = iter 24 72457505 := by
  decide +kernel
/-- Cell 2 at j = 3494: u = 7 + 3494*8 = 27959, B = 16104466, arrivals 124/178. -/
theorem cell2_arrivals :
    iter 124 16104466 = 1 ∧ iter 178 144940193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16104466 ↔ P 144940193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 16104466 = iter 177 144940193 := by
  decide +kernel
/-- Cell 3 at j = 3494: u = 11 + 3494*16 = 55915, B = 32207122, arrivals 68/171. -/
theorem cell3_arrivals :
    iter 68 32207122 = 1 ∧ iter 171 289864097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32207122 ↔ P 289864097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32207122 ≠ iter k 289864097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3494: u = 19 + 3494*32 = 111827, B = 64412434, arrivals 99/153. -/
theorem cell4_arrivals :
    iter 99 64412434 = 1 ∧ iter 153 579711905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64412434 ↔ P 579711905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 64412434 = iter 152 579711905 := by
  decide +kernel
/-- Cell 5 at j = 3494: u = 3 + 3494*64 = 223619, B = 128804626, arrivals 192/173. -/
theorem cell5_arrivals :
    iter 192 128804626 = 1 ∧ iter 173 1159241633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128804626 ↔ P 1159241633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128804626 ≠ iter k 1159241633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3494: u = 99 + 3494*128 = 447331, B = 257662738, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 257662738 = 1 ∧ iter 182 2318964641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257662738 ↔ P 2318964641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 344. -/
theorem cell6_meet : iter 159 257662738 = iter 159 2318964641 := by
  decide +kernel
/-- Cell 7 at j = 3494: u = 35 + 3494*256 = 894499, B = 515231506, arrivals 110/72. -/
theorem cell7_arrivals :
    iter 110 515231506 = 1 ∧ iter 72 4637083553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515231506 ↔ P 4637083553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 515231506 = iter 109 4637083553 := by
  decide +kernel
/-- Cell 8 at j = 3494: u = 419 + 3494*512 = 1789347, B = 1030663954, arrivals 176/214. -/
theorem cell8_arrivals :
    iter 176 1030663954 = 1 ∧ iter 214 9275975585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030663954 ↔ P 9275975585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 213, value 2. -/
theorem cell8_meet : iter 213 1030663954 = iter 213 9275975585 := by
  decide +kernel
/-- Cell 9 at j = 3494: u = 675 + 3494*1024 = 3578531, B = 2061233938, arrivals 158/242. -/
theorem cell9_arrivals :
    iter 158 2061233938 = 1 ∧ iter 242 18551105441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2061233938 ↔ P 18551105441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 2061233938 = iter 241 18551105441 := by
  decide +kernel
/-- Cell 10 at j = 3494: u = 163 + 3494*2048 = 7155875, B = 4121784082, arrivals 124/124. -/
theorem cell10_arrivals :
    iter 124 4121784082 = 1 ∧ iter 124 37096056737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4121784082 ↔ P 37096056737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 54, value 64622. -/
theorem cell10_meet : iter 54 4121784082 = iter 54 37096056737 := by
  decide +kernel
/-- Cell 11 at j = 3494: u = 1187 + 3494*4096 = 14312611, B = 8244064018, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 8244064018 = 1 ∧ iter 160 74196576161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8244064018 ↔ P 74196576161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 4493. -/
theorem cell11_meet : iter 127 8244064018 = iter 127 74196576161 := by
  decide +kernel
/-- Cell 12 at j = 3494: u = 7331 + 3494*8192 = 28630179, B = 16490983186, arrivals 188/199. -/
theorem cell12_arrivals :
    iter 188 16490983186 = 1 ∧ iter 199 148418848673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16490983186 ↔ P 148418848673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16490983186 ≠ iter k 148418848673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3494: u = 3235 + 3494*16384 = 57248931, B = 32975384338, arrivals 162/181. -/
theorem cell13_arrivals :
    iter 162 32975384338 = 1 ∧ iter 181 296778459041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32975384338 ↔ P 296778459041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32975384338 ≠ iter k 296778459041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3494: u = 11427 + 3494*32768 = 114502819, B = 65953623826, arrivals 109/201. -/
theorem cell14_arrivals :
    iter 109 65953623826 = 1 ∧ iter 201 593582614433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65953623826 ↔ P 593582614433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 65953623826 = iter 200 593582614433 := by
  decide +kernel
/-- Cell 16 at j = 3494: u = 27811 + 3494*131072 = 457993379, B = 263804186386, arrivals 119/108. -/
theorem cell16_arrivals :
    iter 119 263804186386 = 1 ∧ iter 108 2374237677473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263804186386 ↔ P 2374237677473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 263804186386 ≠ iter k 2374237677473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3494: u = 224419 + 3494*262144 = 916155555, B = 527705599762, arrivals 185/131. -/
theorem cell17_arrivals :
    iter 185 527705599762 = 1 ∧ iter 131 4749350397857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527705599762 ↔ P 4749350397857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 527705599762 = iter 184 4749350397857 := by
  decide +kernel
/-- Cell 18 at j = 3494: u = 93347 + 3494*524288 = 1831955619, B = 1055206436626, arrivals 167/132. -/
theorem cell18_arrivals :
    iter 167 1055206436626 = 1 ∧ iter 132 9496857929633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055206436626 ↔ P 9496857929633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1055206436626 ≠ iter k 9496857929633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3494: u = 409824419 + 3494*452984832 = 1583138827427, B = 911887964598034, arrivals 218/321. -/
theorem cell28_arrivals :
    iter 218 911887964598034 = 1 ∧ iter 321 8206991681382305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911887964598034 ↔ P 8206991681382305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 911887964598034 ≠ iter k 8206991681382305 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3494: [3, 5, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32207122 ≠ iter k 289864097 ∧
    iter k 128804626 ≠ iter k 1159241633 ∧
    iter k 16490983186 ≠ iter k 148418848673 ∧
    iter k 32975384338 ≠ iter k 296778459041 ∧
    iter k 263804186386 ≠ iter k 2374237677473 ∧
    iter k 1055206436626 ≠ iter k 9496857929633 ∧
    iter k 911887964598034 ≠ iter k 8206991681382305 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3494
