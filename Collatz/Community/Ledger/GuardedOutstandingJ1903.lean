set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1903.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1903, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1903 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1903.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1903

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










/-- Cell 0 at j = 1903: u = 0 + 1903*2 = 3806, B = 2192338, arrivals 137/118. -/
theorem cell0_arrivals :
    iter 137 2192338 = 1 ∧ iter 118 19731041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2192338 ↔ P 19731041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2192338 ≠ iter k 19731041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1903: u = 1 + 1903*4 = 7613, B = 4385170, arrivals 65/138. -/
theorem cell1_arrivals :
    iter 65 4385170 = 1 ∧ iter 138 39466529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4385170 ↔ P 39466529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4385170 ≠ iter k 39466529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1903: u = 7 + 1903*8 = 15231, B = 8773138, arrivals 115/115. -/
theorem cell2_arrivals :
    iter 115 8773138 = 1 ∧ iter 115 78958241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8773138 ↔ P 78958241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 7148. -/
theorem cell2_meet : iter 80 8773138 = iter 80 78958241 := by
  decide +kernel
/-- Cell 3 at j = 1903: u = 11 + 1903*16 = 30459, B = 17544466, arrivals 83/102. -/
theorem cell3_arrivals :
    iter 83 17544466 = 1 ∧ iter 102 157900193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17544466 ↔ P 157900193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17544466 ≠ iter k 157900193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1903: u = 19 + 1903*32 = 60915, B = 35087122, arrivals 84/117. -/
theorem cell4_arrivals :
    iter 84 35087122 = 1 ∧ iter 117 315784097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35087122 ↔ P 315784097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35087122 ≠ iter k 315784097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1903: u = 3 + 1903*64 = 121795, B = 70154002, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 70154002 = 1 ∧ iter 169 631386017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70154002 ↔ P 631386017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 4566548. -/
theorem cell5_meet : iter 61 70154002 = iter 61 631386017 := by
  decide +kernel
/-- Cell 6 at j = 1903: u = 99 + 1903*128 = 243683, B = 140361490, arrivals 135/143. -/
theorem cell6_arrivals :
    iter 135 140361490 = 1 ∧ iter 143 1263253409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140361490 ↔ P 1263253409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 140361490 = iter 142 1263253409 := by
  decide +kernel
/-- Cell 7 at j = 1903: u = 35 + 1903*256 = 487203, B = 280629010, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 280629010 = 1 ∧ iter 136 2525661089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280629010 ↔ P 2525661089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 63212825. -/
theorem cell7_meet : iter 18 280629010 = iter 18 2525661089 := by
  decide +kernel
/-- Cell 8 at j = 1903: u = 419 + 1903*512 = 974755, B = 561458962, arrivals 175/248. -/
theorem cell8_arrivals :
    iter 175 561458962 = 1 ∧ iter 248 5053130657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561458962 ↔ P 5053130657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 561458962 ≠ iter k 5053130657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1903: u = 675 + 1903*1024 = 1949347, B = 1122823954, arrivals 138/268. -/
theorem cell9_arrivals :
    iter 138 1122823954 = 1 ∧ iter 268 10105415585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122823954 ↔ P 10105415585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 267, value 2. -/
theorem cell9_meet : iter 267 1122823954 = iter 267 10105415585 := by
  decide +kernel
/-- Cell 10 at j = 1903: u = 163 + 1903*2048 = 3897507, B = 2244964114, arrivals 128/212. -/
theorem cell10_arrivals :
    iter 128 2244964114 = 1 ∧ iter 212 20204677025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2244964114 ↔ P 20204677025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2244964114 = iter 211 20204677025 := by
  decide +kernel
/-- Cell 11 at j = 1903: u = 1187 + 1903*4096 = 7795875, B = 4490424082, arrivals 91/167. -/
theorem cell11_arrivals :
    iter 91 4490424082 = 1 ∧ iter 167 40413816737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4490424082 ↔ P 40413816737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4490424082 = iter 166 40413816737 := by
  decide +kernel
/-- Cell 12 at j = 1903: u = 7331 + 1903*8192 = 15596707, B = 8983703314, arrivals 73/125. -/
theorem cell12_arrivals :
    iter 73 8983703314 = 1 ∧ iter 125 80853329825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8983703314 ↔ P 80853329825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 124, value 2. -/
theorem cell12_meet : iter 124 8983703314 = iter 124 80853329825 := by
  decide +kernel
/-- Cell 13 at j = 1903: u = 3235 + 1903*16384 = 31181987, B = 17960824594, arrivals 112/112. -/
theorem cell13_arrivals :
    iter 112 17960824594 = 1 ∧ iter 112 161647421345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17960824594 ↔ P 161647421345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 12657242. -/
theorem cell13_meet : iter 39 17960824594 = iter 39 161647421345 := by
  decide +kernel
/-- Cell 14 at j = 1903: u = 11427 + 1903*32768 = 62368931, B = 35924504338, arrivals 113/197. -/
theorem cell14_arrivals :
    iter 113 35924504338 = 1 ∧ iter 197 323320539041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35924504338 ↔ P 323320539041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 35924504338 = iter 196 323320539041 := by
  decide +kernel
/-- Cell 16 at j = 1903: u = 27811 + 1903*131072 = 249457827, B = 143687708434, arrivals 153/237. -/
theorem cell16_arrivals :
    iter 153 143687708434 = 1 ∧ iter 237 1293189375905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143687708434 ↔ P 1293189375905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 236, value 2. -/
theorem cell16_meet : iter 236 143687708434 = iter 236 1293189375905 := by
  decide +kernel
/-- Cell 17 at j = 1903: u = 224419 + 1903*262144 = 499084451, B = 287472643858, arrivals 219/219. -/
theorem cell17_arrivals :
    iter 219 287472643858 = 1 ∧ iter 219 2587253794721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287472643858 ↔ P 2587253794721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 563375. -/
theorem cell17_meet : iter 57 287472643858 = iter 57 2587253794721 := by
  decide +kernel
/-- Cell 18 at j = 1903: u = 93347 + 1903*524288 = 997813411, B = 574740524818, arrivals 155/258. -/
theorem cell18_arrivals :
    iter 155 574740524818 = 1 ∧ iter 258 5172664723361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574740524818 ↔ P 5172664723361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 574740524818 ≠ iter k 5172664723361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1903: u = 409824419 + 1903*452984832 = 862439959715, B = 496765416795922, arrivals 236/187. -/
theorem cell28_arrivals :
    iter 236 496765416795922 = 1 ∧ iter 187 4470888751163297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496765416795922 ↔ P 4470888751163297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 496765416795922 ≠ iter k 4470888751163297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1903: [0, 1, 3, 4, 8, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2192338 ≠ iter k 19731041 ∧
    iter k 4385170 ≠ iter k 39466529 ∧
    iter k 17544466 ≠ iter k 157900193 ∧
    iter k 35087122 ≠ iter k 315784097 ∧
    iter k 561458962 ≠ iter k 5053130657 ∧
    iter k 574740524818 ≠ iter k 5172664723361 ∧
    iter k 496765416795922 ≠ iter k 4470888751163297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1903
