set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2833.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2833, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2833 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2833.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2833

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










/-- Cell 0 at j = 2833: u = 0 + 2833*2 = 5666, B = 3263698, arrivals 136/117. -/
theorem cell0_arrivals :
    iter 136 3263698 = 1 ∧ iter 117 29373281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3263698 ↔ P 29373281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3263698 ≠ iter k 29373281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2833: u = 1 + 2833*4 = 11333, B = 6527890, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 6527890 = 1 ∧ iter 83 58751009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6527890 ↔ P 58751009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 124211. -/
theorem cell1_meet : iter 39 6527890 = iter 39 58751009 := by
  decide +kernel
/-- Cell 2 at j = 2833: u = 7 + 2833*8 = 22671, B = 13058578, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 13058578 = 1 ∧ iter 81 117527201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13058578 ↔ P 117527201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 5177. -/
theorem cell2_meet : iter 43 13058578 = iter 43 117527201 := by
  decide +kernel
/-- Cell 3 at j = 2833: u = 11 + 2833*16 = 45339, B = 26115346, arrivals 82/120. -/
theorem cell3_arrivals :
    iter 82 26115346 = 1 ∧ iter 120 235038113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26115346 ↔ P 235038113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 26115346 = iter 119 235038113 := by
  decide +kernel
/-- Cell 4 at j = 2833: u = 19 + 2833*32 = 90675, B = 52228882, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 52228882 = 1 ∧ iter 121 470059937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52228882 ↔ P 470059937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 533. -/
theorem cell4_meet : iter 99 52228882 = iter 99 470059937 := by
  decide +kernel
/-- Cell 5 at j = 2833: u = 3 + 2833*64 = 181315, B = 104437522, arrivals 160/122. -/
theorem cell5_arrivals :
    iter 160 104437522 = 1 ∧ iter 122 939937697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104437522 ↔ P 939937697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 104437522 = iter 159 939937697 := by
  decide +kernel
/-- Cell 6 at j = 2833: u = 99 + 2833*128 = 362723, B = 208928530, arrivals 123/161. -/
theorem cell6_arrivals :
    iter 123 208928530 = 1 ∧ iter 161 1880356769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208928530 ↔ P 1880356769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 208928530 = iter 160 1880356769 := by
  decide +kernel
/-- Cell 7 at j = 2833: u = 35 + 2833*256 = 725283, B = 417763090, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 417763090 = 1 ∧ iter 162 3759867809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417763090 ↔ P 3759867809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 62735222. -/
theorem cell7_meet : iter 17 417763090 = iter 17 3759867809 := by
  decide +kernel
/-- Cell 8 at j = 2833: u = 419 + 2833*512 = 1450915, B = 835727122, arrivals 182/144. -/
theorem cell8_arrivals :
    iter 182 835727122 = 1 ∧ iter 144 7521544097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835727122 ↔ P 7521544097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 835727122 = iter 181 7521544097 := by
  decide +kernel
/-- Cell 9 at j = 2833: u = 675 + 2833*1024 = 2901667, B = 1671360274, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1671360274 = 1 ∧ iter 91 15042242465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1671360274 ↔ P 15042242465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 14890106. -/
theorem cell9_meet : iter 29 1671360274 = iter 29 15042242465 := by
  decide +kernel
/-- Cell 10 at j = 2833: u = 163 + 2833*2048 = 5802147, B = 3342036754, arrivals 138/211. -/
theorem cell10_arrivals :
    iter 138 3342036754 = 1 ∧ iter 211 30078330785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3342036754 ↔ P 30078330785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3342036754 ≠ iter k 30078330785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2833: u = 1187 + 2833*4096 = 11605155, B = 6684569362, arrivals 139/93. -/
theorem cell11_arrivals :
    iter 139 6684569362 = 1 ∧ iter 93 60161124257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6684569362 ↔ P 60161124257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6684569362 = iter 138 60161124257 := by
  decide +kernel
/-- Cell 12 at j = 2833: u = 7331 + 2833*8192 = 23215267, B = 13371993874, arrivals 205/213. -/
theorem cell12_arrivals :
    iter 205 13371993874 = 1 ∧ iter 213 120347944865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13371993874 ↔ P 120347944865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 13371993874 = iter 212 120347944865 := by
  decide +kernel
/-- Cell 13 at j = 2833: u = 3235 + 2833*16384 = 46419107, B = 26737405714, arrivals 141/279. -/
theorem cell13_arrivals :
    iter 141 26737405714 = 1 ∧ iter 279 240636651425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26737405714 ↔ P 240636651425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 278, value 2. -/
theorem cell13_meet : iter 278 26737405714 = iter 278 240636651425 := by
  decide +kernel
/-- Cell 14 at j = 2833: u = 11427 + 2833*32768 = 92843171, B = 53477666578, arrivals 96/196. -/
theorem cell14_arrivals :
    iter 96 53477666578 = 1 ∧ iter 196 481298999201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53477666578 ↔ P 481298999201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 53477666578 = iter 195 481298999201 := by
  decide +kernel
/-- Cell 16 at j = 2833: u = 27811 + 2833*131072 = 371354787, B = 213900357394, arrivals 163/152. -/
theorem cell16_arrivals :
    iter 163 213900357394 = 1 ∧ iter 152 1925103216545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213900357394 ↔ P 1925103216545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 213900357394 ≠ iter k 1925103216545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2833: u = 224419 + 2833*262144 = 742878371, B = 427897941778, arrivals 145/199. -/
theorem cell17_arrivals :
    iter 145 427897941778 = 1 ∧ iter 199 3851081476001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427897941778 ↔ P 3851081476001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 427897941778 = iter 198 3851081476001 := by
  decide +kernel
/-- Cell 18 at j = 2833: u = 93347 + 2833*524288 = 1485401251, B = 855591120658, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 855591120658 = 1 ∧ iter 200 7700320085921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855591120658 ↔ P 7700320085921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 10197719. -/
theorem cell18_meet : iter 75 855591120658 = iter 75 7700320085921 := by
  decide +kernel
/-- Cell 28 at j = 2833: u = 409824419 + 2833*452984832 = 1283715853475, B = 739420331601682, arrivals 365/243. -/
theorem cell28_arrivals :
    iter 365 739420331601682 = 1 ∧ iter 243 6654782984415137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739420331601682 ↔ P 6654782984415137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 364, value 2. -/
theorem cell28_meet : iter 364 739420331601682 = iter 364 6654782984415137 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2833: [0, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3263698 ≠ iter k 29373281 ∧
    iter k 3342036754 ≠ iter k 30078330785 ∧
    iter k 213900357394 ≠ iter k 1925103216545 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2833
