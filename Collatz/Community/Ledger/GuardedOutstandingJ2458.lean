set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2458.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2458, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2458 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2458.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2458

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










/-- Cell 0 at j = 2458: u = 0 + 2458*2 = 4916, B = 2831698, arrivals 223/169. -/
theorem cell0_arrivals :
    iter 223 2831698 = 1 ∧ iter 169 25485281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2831698 ↔ P 25485281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 222, value 2. -/
theorem cell0_meet : iter 222 2831698 = iter 222 25485281 := by
  decide +kernel
/-- Cell 1 at j = 2458: u = 1 + 2458*4 = 9833, B = 5663890, arrivals 216/216. -/
theorem cell1_arrivals :
    iter 216 5663890 = 1 ∧ iter 216 50975009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5663890 ↔ P 50975009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 1334. -/
theorem cell1_meet : iter 123 5663890 = iter 123 50975009 := by
  decide +kernel
/-- Cell 2 at j = 2458: u = 7 + 2458*8 = 19671, B = 11330578, arrivals 103/217. -/
theorem cell2_arrivals :
    iter 103 11330578 = 1 ∧ iter 217 101975201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11330578 ↔ P 101975201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 216, value 2. -/
theorem cell2_meet : iter 216 11330578 = iter 216 101975201 := by
  decide +kernel
/-- Cell 3 at j = 2458: u = 11 + 2458*16 = 39339, B = 22659346, arrivals 104/134. -/
theorem cell3_arrivals :
    iter 104 22659346 = 1 ∧ iter 134 203934113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22659346 ↔ P 203934113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 22659346 = iter 133 203934113 := by
  decide +kernel
/-- Cell 4 at j = 2458: u = 19 + 2458*32 = 78675, B = 45316882, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 45316882 = 1 ∧ iter 97 407851937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45316882 ↔ P 407851937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 66, value 30728. -/
theorem cell4_meet : iter 66 45316882 = iter 66 407851937 := by
  decide +kernel
/-- Cell 5 at j = 2458: u = 3 + 2458*64 = 157315, B = 90613522, arrivals 182/228. -/
theorem cell5_arrivals :
    iter 182 90613522 = 1 ∧ iter 228 815521697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90613522 ↔ P 815521697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 227, value 2. -/
theorem cell5_meet : iter 227 90613522 = iter 227 815521697 := by
  decide +kernel
/-- Cell 6 at j = 2458: u = 99 + 2458*128 = 314723, B = 181280530, arrivals 110/137. -/
theorem cell6_arrivals :
    iter 110 181280530 = 1 ∧ iter 137 1631524769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181280530 ↔ P 1631524769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 181280530 ≠ iter k 1631524769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2458: u = 35 + 2458*256 = 629283, B = 362467090, arrivals 111/108. -/
theorem cell7_arrivals :
    iter 111 362467090 = 1 ∧ iter 108 3262203809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362467090 ↔ P 3262203809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 362467090 ≠ iter k 3262203809 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2458: u = 419 + 2458*512 = 1258915, B = 725135122, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 725135122 = 1 ∧ iter 166 6526216097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725135122 ↔ P 6526216097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 620180165. -/
theorem cell8_meet : iter 24 725135122 = iter 24 6526216097 := by
  decide +kernel
/-- Cell 9 at j = 2458: u = 675 + 2458*1024 = 2517667, B = 1450176274, arrivals 186/167. -/
theorem cell9_arrivals :
    iter 186 1450176274 = 1 ∧ iter 167 13051586465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1450176274 ↔ P 13051586465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1450176274 ≠ iter k 13051586465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2458: u = 163 + 2458*2048 = 5034147, B = 2899668754, arrivals 149/84. -/
theorem cell10_arrivals :
    iter 149 2899668754 = 1 ∧ iter 84 26097018785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2899668754 ↔ P 26097018785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2899668754 ≠ iter k 26097018785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2458: u = 1187 + 2458*4096 = 10069155, B = 5799833362, arrivals 226/226. -/
theorem cell11_arrivals :
    iter 226 5799833362 = 1 ∧ iter 226 52198500257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5799833362 ↔ P 52198500257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 33716. -/
theorem cell11_meet : iter 122 5799833362 = iter 122 52198500257 := by
  decide +kernel
/-- Cell 12 at j = 2458: u = 7331 + 2458*8192 = 20143267, B = 11602521874, arrivals 143/227. -/
theorem cell12_arrivals :
    iter 143 11602521874 = 1 ∧ iter 227 104422696865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11602521874 ↔ P 104422696865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 226, value 2. -/
theorem cell12_meet : iter 226 11602521874 = iter 226 104422696865 := by
  decide +kernel
/-- Cell 13 at j = 2458: u = 3235 + 2458*16384 = 40275107, B = 23198461714, arrivals 228/190. -/
theorem cell13_arrivals :
    iter 228 23198461714 = 1 ∧ iter 190 208786155425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23198461714 ↔ P 208786155425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 23198461714 = iter 227 208786155425 := by
  decide +kernel
/-- Cell 14 at j = 2458: u = 11427 + 2458*32768 = 80555171, B = 46399778578, arrivals 118/229. -/
theorem cell14_arrivals :
    iter 118 46399778578 = 1 ∧ iter 229 417598007201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46399778578 ↔ P 417598007201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46399778578 ≠ iter k 417598007201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2458: u = 27811 + 2458*131072 = 322202787, B = 185588805394, arrivals 193/239. -/
theorem cell16_arrivals :
    iter 193 185588805394 = 1 ∧ iter 239 1670299248545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185588805394 ↔ P 1670299248545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 185588805394 = iter 238 1670299248545 := by
  decide +kernel
/-- Cell 17 at j = 2458: u = 224419 + 2458*262144 = 644574371, B = 371274837778, arrivals 148/186. -/
theorem cell17_arrivals :
    iter 148 371274837778 = 1 ∧ iter 186 3341473540001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371274837778 ↔ P 3341473540001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 371274837778 = iter 185 3341473540001 := by
  decide +kernel
/-- Cell 18 at j = 2458: u = 93347 + 2458*524288 = 1288793251, B = 742344912658, arrivals 187/260. -/
theorem cell18_arrivals :
    iter 187 742344912658 = 1 ∧ iter 260 6681104213921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742344912658 ↔ P 6681104213921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 742344912658 ≠ iter k 6681104213921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2458: u = 409824419 + 2458*452984832 = 1113846541475, B = 641575607889682, arrivals 162/208. -/
theorem cell28_arrivals :
    iter 162 641575607889682 = 1 ∧ iter 208 5774180471007137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641575607889682 ↔ P 5774180471007137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 2. -/
theorem cell28_meet : iter 207 641575607889682 = iter 207 5774180471007137 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2458: [6, 7, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 181280530 ≠ iter k 1631524769 ∧
    iter k 362467090 ≠ iter k 3262203809 ∧
    iter k 1450176274 ≠ iter k 13051586465 ∧
    iter k 2899668754 ≠ iter k 26097018785 ∧
    iter k 46399778578 ≠ iter k 417598007201 ∧
    iter k 742344912658 ≠ iter k 6681104213921 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2458
