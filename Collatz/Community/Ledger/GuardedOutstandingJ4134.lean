set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4134.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4134, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4134 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4134.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4134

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










/-- Cell 0 at j = 4134: u = 0 + 4134*2 = 8268, B = 4762450, arrivals 100/116. -/
theorem cell0_arrivals :
    iter 100 4762450 = 1 ∧ iter 116 42862049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4762450 ↔ P 42862049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 4762450 = iter 115 42862049 := by
  decide +kernel
/-- Cell 1 at j = 4134: u = 1 + 4134*4 = 16537, B = 9525394, arrivals 71/136. -/
theorem cell1_arrivals :
    iter 71 9525394 = 1 ∧ iter 136 85728545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9525394 ↔ P 85728545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9525394 ≠ iter k 85728545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4134: u = 7 + 4134*8 = 33079, B = 19053586, arrivals 118/259. -/
theorem cell2_arrivals :
    iter 118 19053586 = 1 ∧ iter 259 171482273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19053586 ↔ P 171482273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19053586 ≠ iter k 171482273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4134: u = 11 + 4134*16 = 66155, B = 38105362, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 38105362 = 1 ∧ iter 168 342948257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38105362 ↔ P 342948257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 49052. -/
theorem cell3_meet : iter 73 38105362 = iter 73 342948257 := by
  decide +kernel
/-- Cell 4 at j = 4134: u = 19 + 4134*32 = 132307, B = 76208914, arrivals 104/120. -/
theorem cell4_arrivals :
    iter 104 76208914 = 1 ∧ iter 120 685880225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76208914 ↔ P 685880225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 76208914 = iter 119 685880225 := by
  decide +kernel
/-- Cell 5 at j = 4134: u = 3 + 4134*64 = 264579, B = 152397586, arrivals 132/159. -/
theorem cell5_arrivals :
    iter 132 152397586 = 1 ∧ iter 159 1371578273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152397586 ↔ P 1371578273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152397586 ≠ iter k 1371578273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4134: u = 99 + 4134*128 = 529251, B = 304848658, arrivals 141/122. -/
theorem cell6_arrivals :
    iter 141 304848658 = 1 ∧ iter 122 2743637921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304848658 ↔ P 2743637921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 304848658 ≠ iter k 2743637921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4134: u = 35 + 4134*256 = 1058339, B = 609603346, arrivals 180/77. -/
theorem cell7_arrivals :
    iter 180 609603346 = 1 ∧ iter 77 5486430113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609603346 ↔ P 5486430113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 609603346 ≠ iter k 5486430113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4134: u = 419 + 4134*512 = 2117027, B = 1219407634, arrivals 143/108. -/
theorem cell8_arrivals :
    iter 143 1219407634 = 1 ∧ iter 108 10974668705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219407634 ↔ P 10974668705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1219407634 ≠ iter k 10974668705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4134: u = 675 + 4134*1024 = 4233891, B = 2438721298, arrivals 144/228. -/
theorem cell9_arrivals :
    iter 144 2438721298 = 1 ∧ iter 228 21948491681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2438721298 ↔ P 21948491681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 227, value 2. -/
theorem cell9_meet : iter 227 2438721298 = iter 227 21948491681 := by
  decide +kernel
/-- Cell 10 at j = 4134: u = 163 + 4134*2048 = 8466595, B = 4876758802, arrivals 183/164. -/
theorem cell10_arrivals :
    iter 183 4876758802 = 1 ∧ iter 164 43890829217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4876758802 ↔ P 43890829217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4876758802 ≠ iter k 43890829217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4134: u = 1187 + 4134*4096 = 16934051, B = 9754013458, arrivals 146/157. -/
theorem cell11_arrivals :
    iter 146 9754013458 = 1 ∧ iter 157 87786121121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9754013458 ↔ P 87786121121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9754013458 ≠ iter k 87786121121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4134: u = 7331 + 4134*8192 = 33873059, B = 19510882066, arrivals 166/231. -/
theorem cell12_arrivals :
    iter 166 19510882066 = 1 ∧ iter 231 175597938593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19510882066 ↔ P 175597938593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19510882066 ≠ iter k 175597938593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4134: u = 3235 + 4134*16384 = 67734691, B = 39015182098, arrivals 129/167. -/
theorem cell13_arrivals :
    iter 129 39015182098 = 1 ∧ iter 167 351136638881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39015182098 ↔ P 351136638881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 39015182098 = iter 166 351136638881 := by
  decide +kernel
/-- Cell 14 at j = 4134: u = 11427 + 4134*32768 = 135474339, B = 78033219346, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 78033219346 = 1 ∧ iter 130 702298974113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78033219346 ↔ P 702298974113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 8699762. -/
theorem cell14_meet : iter 48 78033219346 = iter 48 702298974113 := by
  decide +kernel
/-- Cell 16 at j = 4134: u = 27811 + 4134*131072 = 541879459, B = 312122568466, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 312122568466 = 1 ∧ iter 132 2809103116193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312122568466 ↔ P 2809103116193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 73319024. -/
theorem cell16_meet : iter 39 312122568466 = iter 39 2809103116193 := by
  decide +kernel
/-- Cell 17 at j = 4134: u = 224419 + 4134*262144 = 1083927715, B = 624342363922, arrivals 182/133. -/
theorem cell17_arrivals :
    iter 182 624342363922 = 1 ∧ iter 133 5619081275297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624342363922 ↔ P 5619081275297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 624342363922 ≠ iter k 5619081275297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4134: u = 93347 + 4134*524288 = 2167499939, B = 1248479964946, arrivals 164/134. -/
theorem cell18_arrivals :
    iter 164 1248479964946 = 1 ∧ iter 134 11236319684513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248479964946 ↔ P 11236319684513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1248479964946 = iter 163 11236319684513 := by
  decide +kernel
/-- Cell 28 at j = 4134: u = 409824419 + 4134*452984832 = 1873049119907, B = 1078876293066514, arrivals 215/253. -/
theorem cell28_arrivals :
    iter 215 1078876293066514 = 1 ∧ iter 253 9709886637598625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078876293066514 ↔ P 9709886637598625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1078876293066514 = iter 252 9709886637598625 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 4134: [1, 2, 5, 6, 7, 8, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9525394 ≠ iter k 85728545 ∧
    iter k 19053586 ≠ iter k 171482273 ∧
    iter k 152397586 ≠ iter k 1371578273 ∧
    iter k 304848658 ≠ iter k 2743637921 ∧
    iter k 609603346 ≠ iter k 5486430113 ∧
    iter k 1219407634 ≠ iter k 10974668705 ∧
    iter k 4876758802 ≠ iter k 43890829217 ∧
    iter k 9754013458 ≠ iter k 87786121121 ∧
    iter k 19510882066 ≠ iter k 175597938593 ∧
    iter k 624342363922 ≠ iter k 5619081275297 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4134
