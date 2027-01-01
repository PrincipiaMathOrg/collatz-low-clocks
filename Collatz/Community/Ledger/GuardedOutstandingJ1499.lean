set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1499.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1499, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1499 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1499.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1499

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










/-- Cell 0 at j = 1499: u = 0 + 1499*2 = 2998, B = 1726930, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1726930 = 1 ∧ iter 124 15542369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1726930 ↔ P 15542369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 1370. -/
theorem cell0_meet : iter 42 1726930 = iter 42 15542369 := by
  decide +kernel
/-- Cell 1 at j = 1499: u = 1 + 1499*4 = 5997, B = 3454354, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 3454354 = 1 ∧ iter 71 31089185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3454354 ↔ P 31089185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 1541. -/
theorem cell1_meet : iter 46 3454354 = iter 46 31089185 := by
  decide +kernel
/-- Cell 2 at j = 1499: u = 7 + 1499*8 = 11999, B = 6911506, arrivals 153/164. -/
theorem cell2_arrivals :
    iter 153 6911506 = 1 ∧ iter 164 62203553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6911506 ↔ P 62203553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6911506 ≠ iter k 62203553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1499: u = 11 + 1499*16 = 23995, B = 13821202, arrivals 146/154. -/
theorem cell3_arrivals :
    iter 146 13821202 = 1 ∧ iter 154 124390817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13821202 ↔ P 124390817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 13821202 = iter 153 124390817 := by
  decide +kernel
/-- Cell 4 at j = 1499: u = 19 + 1499*32 = 47987, B = 27640594, arrivals 128/185. -/
theorem cell4_arrivals :
    iter 128 27640594 = 1 ∧ iter 185 248765345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27640594 ↔ P 248765345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27640594 ≠ iter k 248765345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1499: u = 3 + 1499*64 = 95939, B = 55260946, arrivals 194/186. -/
theorem cell5_arrivals :
    iter 194 55260946 = 1 ∧ iter 186 497348513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55260946 ↔ P 497348513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 55260946 = iter 193 497348513 := by
  decide +kernel
/-- Cell 6 at j = 1499: u = 99 + 1499*128 = 191971, B = 110575378, arrivals 187/111. -/
theorem cell6_arrivals :
    iter 187 110575378 = 1 ∧ iter 111 995178401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110575378 ↔ P 995178401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 186, value 2. -/
theorem cell6_meet : iter 186 110575378 = iter 186 995178401 := by
  decide +kernel
/-- Cell 7 at j = 1499: u = 35 + 1499*256 = 383779, B = 221056786, arrivals 226/226. -/
theorem cell7_arrivals :
    iter 226 221056786 = 1 ∧ iter 226 1989511073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221056786 ↔ P 1989511073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 252081821. -/
theorem cell7_meet : iter 22 221056786 = iter 22 1989511073 := by
  decide +kernel
/-- Cell 8 at j = 1499: u = 419 + 1499*512 = 767907, B = 442314514, arrivals 78/162. -/
theorem cell8_arrivals :
    iter 78 442314514 = 1 ∧ iter 162 3980830625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442314514 ↔ P 3980830625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 442314514 = iter 161 3980830625 := by
  decide +kernel
/-- Cell 9 at j = 1499: u = 675 + 1499*1024 = 1535651, B = 884535058, arrivals 79/160. -/
theorem cell9_arrivals :
    iter 79 884535058 = 1 ∧ iter 160 7960815521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884535058 ↔ P 7960815521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 884535058 ≠ iter k 7960815521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1499: u = 163 + 1499*2048 = 3070115, B = 1768386322, arrivals 115/145. -/
theorem cell10_arrivals :
    iter 115 1768386322 = 1 ∧ iter 145 15915476897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1768386322 ↔ P 15915476897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 1768386322 = iter 144 15915476897 := by
  decide +kernel
/-- Cell 11 at j = 1499: u = 1187 + 1499*4096 = 6141091, B = 3537268498, arrivals 192/341. -/
theorem cell11_arrivals :
    iter 192 3537268498 = 1 ∧ iter 341 31835416481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3537268498 ↔ P 31835416481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3537268498 ≠ iter k 31835416481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1499: u = 7331 + 1499*8192 = 12287139, B = 7077392146, arrivals 193/174. -/
theorem cell12_arrivals :
    iter 193 7077392146 = 1 ∧ iter 174 63696529313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7077392146 ↔ P 63696529313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7077392146 ≠ iter k 63696529313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1499: u = 3235 + 1499*16384 = 24562851, B = 14148202258, arrivals 156/164. -/
theorem cell13_arrivals :
    iter 156 14148202258 = 1 ∧ iter 164 127333820321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14148202258 ↔ P 127333820321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 14148202258 = iter 163 127333820321 := by
  decide +kernel
/-- Cell 14 at j = 1499: u = 11427 + 1499*32768 = 49130659, B = 28299259666, arrivals 233/214. -/
theorem cell14_arrivals :
    iter 233 28299259666 = 1 ∧ iter 214 254693336993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28299259666 ↔ P 254693336993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28299259666 ≠ iter k 254693336993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1499: u = 27811 + 1499*131072 = 196504739, B = 113186729746, arrivals 205/205. -/
theorem cell16_arrivals :
    iter 205 113186729746 = 1 ∧ iter 205 1018680567713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113186729746 ↔ P 1018680567713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 224083919. -/
theorem cell16_meet : iter 28 113186729746 = iter 28 1018680567713 := by
  decide +kernel
/-- Cell 17 at j = 1499: u = 224419 + 1499*262144 = 393178275, B = 226470686482, arrivals 217/309. -/
theorem cell17_arrivals :
    iter 217 226470686482 = 1 ∧ iter 309 2038236178337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226470686482 ↔ P 2038236178337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 308, value 2. -/
theorem cell17_meet : iter 308 226470686482 = iter 308 2038236178337 := by
  decide +kernel
/-- Cell 18 at j = 1499: u = 93347 + 1499*524288 = 786001059, B = 452736610066, arrivals 123/169. -/
theorem cell18_arrivals :
    iter 123 452736610066 = 1 ∧ iter 169 4074629490593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452736610066 ↔ P 4074629490593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 452736610066 = iter 168 4074629490593 := by
  decide +kernel
/-- Cell 28 at j = 1499: u = 409824419 + 1499*452984832 = 679434087587, B = 391354034450194, arrivals 174/342. -/
theorem cell28_arrivals :
    iter 174 391354034450194 = 1 ∧ iter 342 3522186310051745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391354034450194 ↔ P 3522186310051745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 341, value 2. -/
theorem cell28_meet : iter 341 391354034450194 = iter 341 3522186310051745 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1499: [2, 4, 9, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6911506 ≠ iter k 62203553 ∧
    iter k 27640594 ≠ iter k 248765345 ∧
    iter k 884535058 ≠ iter k 7960815521 ∧
    iter k 3537268498 ≠ iter k 31835416481 ∧
    iter k 7077392146 ≠ iter k 63696529313 ∧
    iter k 28299259666 ≠ iter k 254693336993 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1499
