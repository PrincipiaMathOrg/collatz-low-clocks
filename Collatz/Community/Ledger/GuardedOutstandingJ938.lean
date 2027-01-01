set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 938.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 938, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 938 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 938.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ938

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










/-- Cell 0 at j = 938: u = 0 + 938*2 = 1876, B = 1080658, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 1080658 = 1 ∧ iter 147 9725921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080658 ↔ P 9725921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 1982. -/
theorem cell0_meet : iter 82 1080658 = iter 82 9725921 := by
  decide +kernel
/-- Cell 1 at j = 938: u = 1 + 938*4 = 3753, B = 2161810, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 2161810 = 1 ∧ iter 83 19456289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2161810 ↔ P 19456289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 346673. -/
theorem cell1_meet : iter 28 2161810 = iter 28 19456289 := by
  decide +kernel
/-- Cell 2 at j = 938: u = 7 + 938*8 = 7511, B = 4326418, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 4326418 = 1 ∧ iter 119 38937761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4326418 ↔ P 38937761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 8930. -/
theorem cell2_meet : iter 85 4326418 = iter 85 38937761 := by
  decide +kernel
/-- Cell 3 at j = 938: u = 11 + 938*16 = 15019, B = 8651026, arrivals 139/150. -/
theorem cell3_arrivals :
    iter 139 8651026 = 1 ∧ iter 150 77859233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8651026 ↔ P 77859233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8651026 ≠ iter k 77859233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 938: u = 19 + 938*32 = 30035, B = 17300242, arrivals 113/159. -/
theorem cell4_arrivals :
    iter 113 17300242 = 1 ∧ iter 159 155702177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17300242 ↔ P 155702177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 17300242 = iter 158 155702177 := by
  decide +kernel
/-- Cell 5 at j = 938: u = 3 + 938*64 = 60035, B = 34580242, arrivals 68/263. -/
theorem cell5_arrivals :
    iter 68 34580242 = 1 ∧ iter 263 311222177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34580242 ↔ P 311222177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34580242 ≠ iter k 311222177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 938: u = 99 + 938*128 = 120163, B = 69213970, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 69213970 = 1 ∧ iter 123 622925729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69213970 ↔ P 622925729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 43949. -/
theorem cell6_meet : iter 55 69213970 = iter 55 622925729 := by
  decide +kernel
/-- Cell 7 at j = 938: u = 35 + 938*256 = 240163, B = 138333970, arrivals 97/154. -/
theorem cell7_arrivals :
    iter 97 138333970 = 1 ∧ iter 154 1245005729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138333970 ↔ P 1245005729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 138333970 ≠ iter k 1245005729 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 938: u = 419 + 938*512 = 480675, B = 276868882, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 276868882 = 1 ∧ iter 106 2491819937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276868882 ↔ P 2491819937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 70161572. -/
theorem cell8_meet : iter 21 276868882 = iter 21 2491819937 := by
  decide +kernel
/-- Cell 9 at j = 938: u = 675 + 938*1024 = 961187, B = 553643794, arrivals 229/164. -/
theorem cell9_arrivals :
    iter 229 553643794 = 1 ∧ iter 164 4982794145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553643794 ↔ P 4982794145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 553643794 ≠ iter k 4982794145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 938: u = 163 + 938*2048 = 1921187, B = 1106603794, arrivals 157/195. -/
theorem cell10_arrivals :
    iter 157 1106603794 = 1 ∧ iter 195 9959434145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106603794 ↔ P 9959434145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 1106603794 = iter 194 9959434145 := by
  decide +kernel
/-- Cell 11 at j = 938: u = 1187 + 938*4096 = 3843235, B = 2213703442, arrivals 158/166. -/
theorem cell11_arrivals :
    iter 158 2213703442 = 1 ∧ iter 166 19923330977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2213703442 ↔ P 19923330977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 2213703442 = iter 165 19923330977 := by
  decide +kernel
/-- Cell 12 at j = 938: u = 7331 + 938*8192 = 7691427, B = 4430262034, arrivals 167/175. -/
theorem cell12_arrivals :
    iter 167 4430262034 = 1 ∧ iter 175 39872358305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4430262034 ↔ P 39872358305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 4430262034 = iter 174 39872358305 := by
  decide +kernel
/-- Cell 13 at j = 938: u = 3235 + 938*16384 = 15371427, B = 8853942034, arrivals 141/195. -/
theorem cell13_arrivals :
    iter 141 8853942034 = 1 ∧ iter 195 79685478305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8853942034 ↔ P 79685478305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 8853942034 = iter 194 79685478305 := by
  decide +kernel
/-- Cell 14 at j = 938: u = 11427 + 938*32768 = 30747811, B = 17710739218, arrivals 142/199. -/
theorem cell14_arrivals :
    iter 142 17710739218 = 1 ∧ iter 199 159396652961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17710739218 ↔ P 159396652961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17710739218 ≠ iter k 159396652961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 938: u = 27811 + 938*131072 = 122973347, B = 70832647954, arrivals 263/263. -/
theorem cell16_arrivals :
    iter 263 70832647954 = 1 ∧ iter 263 637493831585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70832647954 ↔ P 637493831585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 59160584. -/
theorem cell16_meet : iter 34 70832647954 = iter 34 637493831585 := by
  decide +kernel
/-- Cell 17 at j = 938: u = 224419 + 938*262144 = 246115491, B = 141762522898, arrivals 115/245. -/
theorem cell17_arrivals :
    iter 115 141762522898 = 1 ∧ iter 245 1275862706081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141762522898 ↔ P 1275862706081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 141762522898 = iter 244 1275862706081 := by
  decide +kernel
/-- Cell 18 at j = 938: u = 93347 + 938*524288 = 491875491, B = 283320282898, arrivals 265/265. -/
theorem cell18_arrivals :
    iter 265 283320282898 = 1 ∧ iter 265 2549882546081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283320282898 ↔ P 2549882546081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 359793272. -/
theorem cell18_meet : iter 54 283320282898 = iter 54 2549882546081 := by
  decide +kernel
/-- Cell 28 at j = 938: u = 409824419 + 938*452984832 = 425309596835, B = 244978327777042, arrivals 197/205. -/
theorem cell28_arrivals :
    iter 197 244978327777042 = 1 ∧ iter 205 2204804949993377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244978327777042 ↔ P 2204804949993377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 244978327777042 = iter 204 2204804949993377 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 938: [3, 5, 7, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8651026 ≠ iter k 77859233 ∧
    iter k 34580242 ≠ iter k 311222177 ∧
    iter k 138333970 ≠ iter k 1245005729 ∧
    iter k 553643794 ≠ iter k 4982794145 ∧
    iter k 17710739218 ≠ iter k 159396652961 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ938
