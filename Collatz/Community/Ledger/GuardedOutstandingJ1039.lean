set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1039.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1039, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1039 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1039.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1039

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










/-- Cell 0 at j = 1039: u = 0 + 1039*2 = 2078, B = 1197010, arrivals 152/95. -/
theorem cell0_arrivals :
    iter 152 1197010 = 1 ∧ iter 95 10773089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197010 ↔ P 10773089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1197010 ≠ iter k 10773089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1039: u = 1 + 1039*4 = 4157, B = 2394514, arrivals 80/96. -/
theorem cell1_arrivals :
    iter 80 2394514 = 1 ∧ iter 96 21550625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2394514 ↔ P 21550625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2394514 = iter 95 21550625 := by
  decide +kernel
/-- Cell 2 at j = 1039: u = 7 + 1039*8 = 8319, B = 4791826, arrivals 154/127. -/
theorem cell2_arrivals :
    iter 154 4791826 = 1 ∧ iter 127 43126433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4791826 ↔ P 43126433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4791826 ≠ iter k 43126433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1039: u = 11 + 1039*16 = 16635, B = 9581842, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 9581842 = 1 ∧ iter 128 86236577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9581842 ↔ P 86236577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 68, value 182. -/
theorem cell3_meet : iter 68 9581842 = iter 68 86236577 := by
  decide +kernel
/-- Cell 4 at j = 1039: u = 19 + 1039*32 = 33267, B = 19161874, arrivals 67/72. -/
theorem cell4_arrivals :
    iter 67 19161874 = 1 ∧ iter 72 172456865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19161874 ↔ P 172456865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19161874 ≠ iter k 172456865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1039: u = 3 + 1039*64 = 66499, B = 38303506, arrivals 157/176. -/
theorem cell5_arrivals :
    iter 157 38303506 = 1 ∧ iter 176 344731553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38303506 ↔ P 344731553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38303506 ≠ iter k 344731553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1039: u = 99 + 1039*128 = 133091, B = 76660498, arrivals 153/196. -/
theorem cell6_arrivals :
    iter 153 76660498 = 1 ∧ iter 196 689944481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76660498 ↔ P 689944481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 76660498 ≠ iter k 689944481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1039: u = 35 + 1039*256 = 266019, B = 153227026, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 153227026 = 1 ∧ iter 178 1379043233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153227026 ↔ P 1379043233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 34515011. -/
theorem cell7_meet : iter 18 153227026 = iter 18 1379043233 := by
  decide +kernel
/-- Cell 8 at j = 1039: u = 419 + 1039*512 = 532387, B = 306654994, arrivals 179/155. -/
theorem cell8_arrivals :
    iter 179 306654994 = 1 ∧ iter 155 2759894945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306654994 ↔ P 2759894945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 306654994 = iter 178 2759894945 := by
  decide +kernel
/-- Cell 9 at j = 1039: u = 675 + 1039*1024 = 1064611, B = 613216018, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 613216018 = 1 ∧ iter 172 5518944161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613216018 ↔ P 5518944161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 187319. -/
theorem cell9_meet : iter 83 613216018 = iter 83 5518944161 := by
  decide +kernel
/-- Cell 10 at j = 1039: u = 163 + 1039*2048 = 2128035, B = 1225748242, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 1225748242 = 1 ∧ iter 162 11031734177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225748242 ↔ P 11031734177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 21620. -/
theorem cell10_meet : iter 57 1225748242 = iter 57 11031734177 := by
  decide +kernel
/-- Cell 11 at j = 1039: u = 1187 + 1039*4096 = 4256931, B = 2451992338, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 2451992338 = 1 ∧ iter 182 22067931041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2451992338 ↔ P 22067931041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 172991. -/
theorem cell11_meet : iter 55 2451992338 = iter 55 22067931041 := by
  decide +kernel
/-- Cell 12 at j = 1039: u = 7331 + 1039*8192 = 8518819, B = 4906839826, arrivals 202/194. -/
theorem cell12_arrivals :
    iter 202 4906839826 = 1 ∧ iter 194 44161558433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4906839826 ↔ P 44161558433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 4906839826 = iter 201 44161558433 := by
  decide +kernel
/-- Cell 13 at j = 1039: u = 3235 + 1039*16384 = 17026211, B = 9807097618, arrivals 184/160. -/
theorem cell13_arrivals :
    iter 184 9807097618 = 1 ∧ iter 160 88263878561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9807097618 ↔ P 88263878561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 9807097618 = iter 183 88263878561 := by
  decide +kernel
/-- Cell 14 at j = 1039: u = 11427 + 1039*32768 = 34057379, B = 19617050386, arrivals 204/245. -/
theorem cell14_arrivals :
    iter 204 19617050386 = 1 ∧ iter 245 176553453473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19617050386 ↔ P 176553453473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19617050386 ≠ iter k 176553453473 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1039: u = 27811 + 1039*131072 = 136211619, B = 78457892626, arrivals 84/206. -/
theorem cell16_arrivals :
    iter 84 78457892626 = 1 ∧ iter 206 706121033633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78457892626 ↔ P 706121033633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 78457892626 = iter 205 706121033633 := by
  decide +kernel
/-- Cell 17 at j = 1039: u = 224419 + 1039*262144 = 272592035, B = 157013012242, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 157013012242 = 1 ∧ iter 169 1413117110177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157013012242 ↔ P 1413117110177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 10373366. -/
theorem cell17_meet : iter 44 157013012242 = iter 44 1413117110177 := by
  decide +kernel
/-- Cell 18 at j = 1039: u = 93347 + 1039*524288 = 544828579, B = 313821261586, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 313821261586 = 1 ∧ iter 208 2824391354273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313821261586 ↔ P 2824391354273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 56042858. -/
theorem cell18_meet : iter 60 313821261586 = iter 60 2824391354273 := by
  decide +kernel
/-- Cell 28 at j = 1039: u = 409824419 + 1039*452984832 = 471061064867, B = 271331173363474, arrivals 186/308. -/
theorem cell28_arrivals :
    iter 186 271331173363474 = 1 ∧ iter 308 2441980560271265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271331173363474 ↔ P 2441980560271265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 307, value 2. -/
theorem cell28_meet : iter 307 271331173363474 = iter 307 2441980560271265 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1039: [0, 2, 4, 5, 6, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1197010 ≠ iter k 10773089 ∧
    iter k 4791826 ≠ iter k 43126433 ∧
    iter k 19161874 ≠ iter k 172456865 ∧
    iter k 38303506 ≠ iter k 344731553 ∧
    iter k 76660498 ≠ iter k 689944481 ∧
    iter k 19617050386 ≠ iter k 176553453473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1039
