set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2875.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2875, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2875 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2875.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2875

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










/-- Cell 0 at j = 2875: u = 0 + 2875*2 = 5750, B = 3312082, arrivals 60/63. -/
theorem cell0_arrivals :
    iter 60 3312082 = 1 ∧ iter 63 29808737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3312082 ↔ P 29808737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3312082 ≠ iter k 29808737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2875: u = 1 + 2875*4 = 11501, B = 6624658, arrivals 99/183. -/
theorem cell1_arrivals :
    iter 99 6624658 = 1 ∧ iter 183 59621921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6624658 ↔ P 59621921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 6624658 = iter 182 59621921 := by
  decide +kernel
/-- Cell 2 at j = 2875: u = 7 + 2875*8 = 23007, B = 13252114, arrivals 165/165. -/
theorem cell2_arrivals :
    iter 165 13252114 = 1 ∧ iter 165 119269025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13252114 ↔ P 119269025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2774. -/
theorem cell2_meet : iter 120 13252114 = iter 120 119269025 := by
  decide +kernel
/-- Cell 3 at j = 2875: u = 11 + 2875*16 = 46011, B = 26502418, arrivals 185/128. -/
theorem cell3_arrivals :
    iter 185 26502418 = 1 ∧ iter 128 238521761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26502418 ↔ P 238521761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26502418 ≠ iter k 238521761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2875: u = 19 + 2875*32 = 92019, B = 53003026, arrivals 67/148. -/
theorem cell4_arrivals :
    iter 67 53003026 = 1 ∧ iter 148 477027233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53003026 ↔ P 477027233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53003026 ≠ iter k 477027233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2875: u = 3 + 2875*64 = 184003, B = 105985810, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 105985810 = 1 ∧ iter 160 953872289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105985810 ↔ P 953872289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 64, value 862370. -/
theorem cell5_meet : iter 64 105985810 = iter 64 953872289 := by
  decide +kernel
/-- Cell 6 at j = 2875: u = 99 + 2875*128 = 368099, B = 212025106, arrivals 188/123. -/
theorem cell6_arrivals :
    iter 188 212025106 = 1 ∧ iter 123 1908225953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212025106 ↔ P 1908225953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 212025106 ≠ iter k 1908225953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2875: u = 35 + 2875*256 = 736035, B = 423956242, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 423956242 = 1 ∧ iter 189 3815606177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423956242 ↔ P 3815606177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 94, value 5123. -/
theorem cell7_meet : iter 94 423956242 = iter 94 3815606177 := by
  decide +kernel
/-- Cell 8 at j = 2875: u = 419 + 2875*512 = 1472419, B = 848113426, arrivals 133/190. -/
theorem cell8_arrivals :
    iter 133 848113426 = 1 ∧ iter 190 7633020833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848113426 ↔ P 7633020833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 848113426 ≠ iter k 7633020833 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2875: u = 675 + 2875*1024 = 2944675, B = 1696132882, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1696132882 = 1 ∧ iter 191 15265195937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1696132882 ↔ P 15265195937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 1344701. -/
theorem cell9_meet : iter 42 1696132882 = iter 42 15265195937 := by
  decide +kernel
/-- Cell 10 at j = 2875: u = 163 + 2875*2048 = 5888163, B = 3391581970, arrivals 135/135. -/
theorem cell10_arrivals :
    iter 135 3391581970 = 1 ∧ iter 135 30524237729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3391581970 ↔ P 30524237729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 53, value 319040. -/
theorem cell10_meet : iter 53 3391581970 = iter 53 30524237729 := by
  decide +kernel
/-- Cell 11 at j = 2875: u = 1187 + 2875*4096 = 11777187, B = 6783659794, arrivals 193/258. -/
theorem cell11_arrivals :
    iter 193 6783659794 = 1 ∧ iter 258 61052938145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6783659794 ↔ P 61052938145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6783659794 ≠ iter k 61052938145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2875: u = 7331 + 2875*8192 = 23559331, B = 13570174738, arrivals 129/137. -/
theorem cell12_arrivals :
    iter 129 13570174738 = 1 ∧ iter 137 122131572641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13570174738 ↔ P 122131572641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 13570174738 = iter 136 122131572641 := by
  decide +kernel
/-- Cell 13 at j = 2875: u = 3235 + 2875*16384 = 47107235, B = 27133767442, arrivals 252/130. -/
theorem cell13_arrivals :
    iter 252 27133767442 = 1 ∧ iter 130 244203906977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27133767442 ↔ P 244203906977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 27133767442 = iter 251 244203906977 := by
  decide +kernel
/-- Cell 14 at j = 2875: u = 11427 + 2875*32768 = 94219427, B = 54270390034, arrivals 112/299. -/
theorem cell14_arrivals :
    iter 112 54270390034 = 1 ∧ iter 299 488433510305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54270390034 ↔ P 488433510305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54270390034 ≠ iter k 488433510305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2875: u = 27811 + 2875*131072 = 376859811, B = 217071251218, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 217071251218 = 1 ∧ iter 171 1953641260961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217071251218 ↔ P 1953641260961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 429751586. -/
theorem cell16_meet : iter 28 217071251218 = iter 28 1953641260961 := by
  decide +kernel
/-- Cell 17 at j = 2875: u = 224419 + 2875*262144 = 753888419, B = 434239729426, arrivals 142/180. -/
theorem cell17_arrivals :
    iter 142 434239729426 = 1 ∧ iter 180 3908157564833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434239729426 ↔ P 3908157564833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 434239729426 = iter 179 3908157564833 := by
  decide +kernel
/-- Cell 18 at j = 2875: u = 93347 + 2875*524288 = 1507421347, B = 868274695954, arrivals 219/181. -/
theorem cell18_arrivals :
    iter 219 868274695954 = 1 ∧ iter 181 7814472263585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868274695954 ↔ P 7814472263585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 868274695954 = iter 218 7814472263585 := by
  decide +kernel
/-- Cell 28 at j = 2875: u = 409824419 + 2875*452984832 = 1302741216419, B = 750378940657426, arrivals 284/205. -/
theorem cell28_arrivals :
    iter 284 750378940657426 = 1 ∧ iter 205 6753410465916833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750378940657426 ↔ P 6753410465916833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 750378940657426 ≠ iter k 6753410465916833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2875: [0, 3, 4, 6, 8, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3312082 ≠ iter k 29808737 ∧
    iter k 26502418 ≠ iter k 238521761 ∧
    iter k 53003026 ≠ iter k 477027233 ∧
    iter k 212025106 ≠ iter k 1908225953 ∧
    iter k 848113426 ≠ iter k 7633020833 ∧
    iter k 6783659794 ≠ iter k 61052938145 ∧
    iter k 54270390034 ≠ iter k 488433510305 ∧
    iter k 750378940657426 ≠ iter k 6753410465916833 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2875
