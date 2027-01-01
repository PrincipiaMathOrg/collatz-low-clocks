set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 959.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 959, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 959 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 959.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ959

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










/-- Cell 0 at j = 959: u = 0 + 959*2 = 1918, B = 1104850, arrivals 155/79. -/
theorem cell0_arrivals :
    iter 155 1104850 = 1 ∧ iter 79 9943649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104850 ↔ P 9943649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 1104850 = iter 154 9943649 := by
  decide +kernel
/-- Cell 1 at j = 959: u = 1 + 959*4 = 3837, B = 2210194, arrivals 53/53. -/
theorem cell1_arrivals :
    iter 53 2210194 = 1 ∧ iter 53 19891745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2210194 ↔ P 19891745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 821. -/
theorem cell1_meet : iter 32 2210194 = iter 32 19891745 := by
  decide +kernel
/-- Cell 2 at j = 959: u = 7 + 959*8 = 7679, B = 4423186, arrivals 157/184. -/
theorem cell2_arrivals :
    iter 157 4423186 = 1 ∧ iter 184 39808673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4423186 ↔ P 39808673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4423186 ≠ iter k 39808673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 959: u = 11 + 959*16 = 15355, B = 8844562, arrivals 242/112. -/
theorem cell3_arrivals :
    iter 242 8844562 = 1 ∧ iter 112 79601057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8844562 ↔ P 79601057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 241, value 2. -/
theorem cell3_meet : iter 241 8844562 = iter 241 79601057 := by
  decide +kernel
/-- Cell 4 at j = 959: u = 19 + 959*32 = 30707, B = 17687314, arrivals 83/205. -/
theorem cell4_arrivals :
    iter 83 17687314 = 1 ∧ iter 205 159185825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17687314 ↔ P 159185825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 17687314 = iter 204 159185825 := by
  decide +kernel
/-- Cell 5 at j = 959: u = 3 + 959*64 = 61379, B = 35354386, arrivals 103/160. -/
theorem cell5_arrivals :
    iter 103 35354386 = 1 ∧ iter 160 318189473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35354386 ↔ P 318189473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35354386 ≠ iter k 318189473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 959: u = 99 + 959*128 = 122851, B = 70762258, arrivals 142/85. -/
theorem cell6_arrivals :
    iter 142 70762258 = 1 ∧ iter 85 636860321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70762258 ↔ P 636860321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 70762258 ≠ iter k 636860321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 959: u = 35 + 959*256 = 245539, B = 141430546, arrivals 208/208. -/
theorem cell7_arrivals :
    iter 208 141430546 = 1 ∧ iter 208 1272874913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141430546 ↔ P 1272874913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 31857806. -/
theorem cell7_meet : iter 18 141430546 = iter 18 1272874913 := by
  decide +kernel
/-- Cell 8 at j = 959: u = 419 + 959*512 = 491427, B = 283062034, arrivals 106/125. -/
theorem cell8_arrivals :
    iter 106 283062034 = 1 ∧ iter 125 2547558305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283062034 ↔ P 2547558305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 283062034 ≠ iter k 2547558305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 959: u = 675 + 959*1024 = 982691, B = 566030098, arrivals 172/191. -/
theorem cell9_arrivals :
    iter 172 566030098 = 1 ∧ iter 191 5094270881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566030098 ↔ P 5094270881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 566030098 ≠ iter k 5094270881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 959: u = 163 + 959*2048 = 1964195, B = 1131376402, arrivals 89/89. -/
theorem cell10_arrivals :
    iter 89 1131376402 = 1 ∧ iter 89 10182387617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131376402 ↔ P 10182387617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 32, value 3779777. -/
theorem cell10_meet : iter 32 1131376402 = iter 32 10182387617 := by
  decide +kernel
/-- Cell 11 at j = 959: u = 1187 + 959*4096 = 3929251, B = 2263248658, arrivals 90/212. -/
theorem cell11_arrivals :
    iter 90 2263248658 = 1 ∧ iter 212 20369237921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2263248658 ↔ P 20369237921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 2263248658 = iter 211 20369237921 := by
  decide +kernel
/-- Cell 12 at j = 959: u = 7331 + 959*8192 = 7863459, B = 4529352466, arrivals 213/213. -/
theorem cell12_arrivals :
    iter 213 4529352466 = 1 ∧ iter 213 40764172193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4529352466 ↔ P 40764172193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 454985. -/
theorem cell12_meet : iter 64 4529352466 = iter 64 40764172193 := by
  decide +kernel
/-- Cell 13 at j = 959: u = 3235 + 959*16384 = 15715491, B = 9052122898, arrivals 168/214. -/
theorem cell13_arrivals :
    iter 168 9052122898 = 1 ∧ iter 214 81469106081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9052122898 ↔ P 81469106081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 9052122898 = iter 213 81469106081 := by
  decide +kernel
/-- Cell 14 at j = 959: u = 11427 + 959*32768 = 31435939, B = 18107100946, arrivals 131/196. -/
theorem cell14_arrivals :
    iter 131 18107100946 = 1 ∧ iter 196 162963908513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18107100946 ↔ P 162963908513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18107100946 ≠ iter k 162963908513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 959: u = 27811 + 959*131072 = 125725859, B = 72418094866, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 72418094866 = 1 ∧ iter 141 651762853793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72418094866 ↔ P 651762853793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 606215. -/
theorem cell16_meet : iter 66 72418094866 = iter 66 651762853793 := by
  decide +kernel
/-- Cell 17 at j = 959: u = 224419 + 959*262144 = 251620515, B = 144933416722, arrivals 145/199. -/
theorem cell17_arrivals :
    iter 145 144933416722 = 1 ∧ iter 199 1304400750497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144933416722 ↔ P 1304400750497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 144933416722 = iter 198 1304400750497 := by
  decide +kernel
/-- Cell 18 at j = 959: u = 93347 + 959*524288 = 502885539, B = 289662070546, arrivals 146/146. -/
theorem cell18_arrivals :
    iter 146 289662070546 = 1 ∧ iter 146 2606958634913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289662070546 ↔ P 2606958634913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 145322201. -/
theorem cell18_meet : iter 49 289662070546 = iter 49 2606958634913 := by
  decide +kernel
/-- Cell 28 at j = 959: u = 409824419 + 959*452984832 = 434822278307, B = 250457632304914, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 250457632304914 = 1 ∧ iter 148 2254118690744225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250457632304914 ↔ P 2254118690744225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 44125235210. -/
theorem cell28_meet : iter 41 250457632304914 = iter 41 2254118690744225 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 959: [2, 5, 6, 8, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4423186 ≠ iter k 39808673 ∧
    iter k 35354386 ≠ iter k 318189473 ∧
    iter k 70762258 ≠ iter k 636860321 ∧
    iter k 283062034 ≠ iter k 2547558305 ∧
    iter k 566030098 ≠ iter k 5094270881 ∧
    iter k 18107100946 ≠ iter k 162963908513 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ959
