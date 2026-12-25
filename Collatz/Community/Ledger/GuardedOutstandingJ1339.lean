set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1339.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1339, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1339 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1339.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1339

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










/-- Cell 0 at j = 1339: u = 0 + 1339*2 = 2678, B = 1542610, arrivals 54/89. -/
theorem cell0_arrivals :
    iter 54 1542610 = 1 ∧ iter 89 13883489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1542610 ↔ P 13883489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1542610 ≠ iter k 13883489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1339: u = 1 + 1339*4 = 5357, B = 3085714, arrivals 71/139. -/
theorem cell1_arrivals :
    iter 71 3085714 = 1 ∧ iter 139 27771425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3085714 ↔ P 27771425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 3085714 = iter 138 27771425 := by
  decide +kernel
/-- Cell 2 at j = 1339: u = 7 + 1339*8 = 10719, B = 6174226, arrivals 148/167. -/
theorem cell2_arrivals :
    iter 148 6174226 = 1 ∧ iter 167 55568033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6174226 ↔ P 55568033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6174226 ≠ iter k 55568033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1339: u = 11 + 1339*16 = 21435, B = 12346642, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 12346642 = 1 ∧ iter 92 111119777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12346642 ↔ P 111119777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 879968. -/
theorem cell3_meet : iter 26 12346642 = iter 26 111119777 := by
  decide +kernel
/-- Cell 4 at j = 1339: u = 19 + 1339*32 = 42867, B = 24691474, arrivals 74/150. -/
theorem cell4_arrivals :
    iter 74 24691474 = 1 ∧ iter 150 222223265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24691474 ↔ P 222223265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 24691474 = iter 149 222223265 := by
  decide +kernel
/-- Cell 5 at j = 1339: u = 3 + 1339*64 = 85699, B = 49362706, arrivals 97/159. -/
theorem cell5_arrivals :
    iter 97 49362706 = 1 ∧ iter 159 444264353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49362706 ↔ P 444264353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 49362706 = iter 158 444264353 := by
  decide +kernel
/-- Cell 6 at j = 1339: u = 99 + 1339*128 = 171491, B = 98778898, arrivals 114/152. -/
theorem cell6_arrivals :
    iter 114 98778898 = 1 ∧ iter 152 889010081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98778898 ↔ P 889010081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 98778898 = iter 151 889010081 := by
  decide +kernel
/-- Cell 7 at j = 1339: u = 35 + 1339*256 = 342819, B = 197463826, arrivals 172/153. -/
theorem cell7_arrivals :
    iter 172 197463826 = 1 ∧ iter 153 1777174433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197463826 ↔ P 1777174433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 197463826 ≠ iter k 1777174433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1339: u = 419 + 1339*512 = 685987, B = 395128594, arrivals 173/116. -/
theorem cell8_arrivals :
    iter 173 395128594 = 1 ∧ iter 116 3556157345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395128594 ↔ P 3556157345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 395128594 ≠ iter k 3556157345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1339: u = 675 + 1339*1024 = 1371811, B = 790163218, arrivals 117/163. -/
theorem cell9_arrivals :
    iter 117 790163218 = 1 ∧ iter 163 7111468961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790163218 ↔ P 7111468961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 790163218 = iter 162 7111468961 := by
  decide +kernel
/-- Cell 10 at j = 1339: u = 163 + 1339*2048 = 2742435, B = 1579642642, arrivals 175/156. -/
theorem cell10_arrivals :
    iter 175 1579642642 = 1 ∧ iter 156 14216783777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1579642642 ↔ P 14216783777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1579642642 ≠ iter k 14216783777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1339: u = 1187 + 1339*4096 = 5485731, B = 3159781138, arrivals 176/149. -/
theorem cell11_arrivals :
    iter 176 3159781138 = 1 ∧ iter 149 28438030241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3159781138 ↔ P 28438030241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3159781138 ≠ iter k 28438030241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1339: u = 7331 + 1339*8192 = 10976419, B = 6322417426, arrivals 215/177. -/
theorem cell12_arrivals :
    iter 215 6322417426 = 1 ∧ iter 177 56901756833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6322417426 ↔ P 56901756833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 6322417426 = iter 214 56901756833 := by
  decide +kernel
/-- Cell 13 at j = 1339: u = 3235 + 1339*16384 = 21941411, B = 12638252818, arrivals 121/105. -/
theorem cell13_arrivals :
    iter 121 12638252818 = 1 ∧ iter 105 113744275361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12638252818 ↔ P 113744275361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 2. -/
theorem cell13_meet : iter 120 12638252818 = iter 120 113744275361 := by
  decide +kernel
/-- Cell 14 at j = 1339: u = 11427 + 1339*32768 = 43887779, B = 25279360786, arrivals 244/152. -/
theorem cell14_arrivals :
    iter 244 25279360786 = 1 ∧ iter 152 227514247073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25279360786 ↔ P 227514247073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 25279360786 = iter 243 227514247073 := by
  decide +kernel
/-- Cell 16 at j = 1339: u = 27811 + 1339*131072 = 175533219, B = 101107134226, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 101107134226 = 1 ∧ iter 108 909964208033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101107134226 ↔ P 909964208033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 200169074. -/
theorem cell16_meet : iter 28 101107134226 = iter 28 909964208033 := by
  decide +kernel
/-- Cell 17 at j = 1339: u = 224419 + 1339*262144 = 351235235, B = 202311495442, arrivals 152/125. -/
theorem cell17_arrivals :
    iter 152 202311495442 = 1 ∧ iter 125 1820803458977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202311495442 ↔ P 1820803458977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 202311495442 ≠ iter k 1820803458977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1339: u = 93347 + 1339*524288 = 702114979, B = 404418227986, arrivals 110/210. -/
theorem cell18_arrivals :
    iter 110 404418227986 = 1 ∧ iter 210 3639764051873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404418227986 ↔ P 3639764051873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 404418227986 = iter 209 3639764051873 := by
  decide +kernel
/-- Cell 28 at j = 1339: u = 409824419 + 1339*452984832 = 606956514467, B = 349606952333074, arrivals 207/226. -/
theorem cell28_arrivals :
    iter 207 349606952333074 = 1 ∧ iter 226 3146462570997665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349606952333074 ↔ P 3146462570997665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 349606952333074 ≠ iter k 3146462570997665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1339: [0, 2, 7, 8, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1542610 ≠ iter k 13883489 ∧
    iter k 6174226 ≠ iter k 55568033 ∧
    iter k 197463826 ≠ iter k 1777174433 ∧
    iter k 395128594 ≠ iter k 3556157345 ∧
    iter k 1579642642 ≠ iter k 14216783777 ∧
    iter k 3159781138 ≠ iter k 28438030241 ∧
    iter k 202311495442 ≠ iter k 1820803458977 ∧
    iter k 349606952333074 ≠ iter k 3146462570997665 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1339
