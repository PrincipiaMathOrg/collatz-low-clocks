set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3932.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3932, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3932 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3932.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3932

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










/-- Cell 0 at j = 3932: u = 0 + 3932*2 = 7864, B = 4529746, arrivals 138/92. -/
theorem cell0_arrivals :
    iter 138 4529746 = 1 ∧ iter 92 40767713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4529746 ↔ P 40767713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4529746 = iter 137 40767713 := by
  decide +kernel
/-- Cell 1 at j = 3932: u = 1 + 3932*4 = 15729, B = 9059986, arrivals 63/147. -/
theorem cell1_arrivals :
    iter 63 9059986 = 1 ∧ iter 147 81539873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9059986 ↔ P 81539873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9059986 = iter 146 81539873 := by
  decide +kernel
/-- Cell 2 at j = 3932: u = 7 + 3932*8 = 31463, B = 18122770, arrivals 67/102. -/
theorem cell2_arrivals :
    iter 67 18122770 = 1 ∧ iter 102 163104929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18122770 ↔ P 163104929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18122770 ≠ iter k 163104929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3932: u = 11 + 3932*16 = 62923, B = 36243730, arrivals 114/149. -/
theorem cell3_arrivals :
    iter 114 36243730 = 1 ∧ iter 149 326193569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36243730 ↔ P 326193569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36243730 ≠ iter k 326193569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3932: u = 19 + 3932*32 = 125843, B = 72485650, arrivals 80/169. -/
theorem cell4_arrivals :
    iter 80 72485650 = 1 ∧ iter 169 652370849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72485650 ↔ P 652370849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72485650 ≠ iter k 652370849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3932: u = 3 + 3932*64 = 251651, B = 144951058, arrivals 208/143. -/
theorem cell5_arrivals :
    iter 208 144951058 = 1 ∧ iter 143 1304559521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144951058 ↔ P 1304559521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144951058 ≠ iter k 1304559521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3932: u = 99 + 3932*128 = 503395, B = 289955602, arrivals 68/133. -/
theorem cell6_arrivals :
    iter 68 289955602 = 1 ∧ iter 133 2609600417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289955602 ↔ P 2609600417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289955602 ≠ iter k 2609600417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3932: u = 35 + 3932*256 = 1006627, B = 579817234, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 579817234 = 1 ∧ iter 145 5218355105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579817234 ↔ P 5218355105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58047194. -/
theorem cell7_meet : iter 16 579817234 = iter 16 5218355105 := by
  decide +kernel
/-- Cell 8 at j = 3932: u = 419 + 3932*512 = 2013603, B = 1159835410, arrivals 219/135. -/
theorem cell8_arrivals :
    iter 219 1159835410 = 1 ∧ iter 135 10438518689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159835410 ↔ P 10438518689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1159835410 = iter 218 10438518689 := by
  decide +kernel
/-- Cell 9 at j = 3932: u = 675 + 3932*1024 = 4027043, B = 2319576850, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2319576850 = 1 ∧ iter 182 20876191649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2319576850 ↔ P 20876191649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 36737867. -/
theorem cell9_meet : iter 25 2319576850 = iter 25 20876191649 := by
  decide +kernel
/-- Cell 10 at j = 3932: u = 163 + 3932*2048 = 8052899, B = 4638469906, arrivals 148/213. -/
theorem cell10_arrivals :
    iter 148 4638469906 = 1 ∧ iter 213 41746229153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4638469906 ↔ P 41746229153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4638469906 ≠ iter k 41746229153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3932: u = 1187 + 3932*4096 = 16106659, B = 9277435666, arrivals 130/119. -/
theorem cell11_arrivals :
    iter 130 9277435666 = 1 ∧ iter 119 83496920993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9277435666 ↔ P 83496920993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9277435666 ≠ iter k 83496920993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3932: u = 7331 + 3932*8192 = 32218275, B = 18557726482, arrivals 139/253. -/
theorem cell12_arrivals :
    iter 139 18557726482 = 1 ∧ iter 253 167019538337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18557726482 ↔ P 167019538337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 252, value 2. -/
theorem cell12_meet : iter 252 18557726482 = iter 252 167019538337 := by
  decide +kernel
/-- Cell 13 at j = 3932: u = 3235 + 3932*16384 = 64425123, B = 37108870930, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 37108870930 = 1 ∧ iter 186 333979838369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37108870930 ↔ P 333979838369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 223408307. -/
theorem cell13_meet : iter 47 37108870930 = iter 47 333979838369 := by
  decide +kernel
/-- Cell 14 at j = 3932: u = 11427 + 3932*32768 = 128855203, B = 74220597010, arrivals 179/122. -/
theorem cell14_arrivals :
    iter 179 74220597010 = 1 ∧ iter 122 667985373089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74220597010 ↔ P 667985373089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74220597010 ≠ iter k 667985373089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3932: u = 27811 + 3932*131072 = 515402915, B = 296872079122, arrivals 108/246. -/
theorem cell16_arrivals :
    iter 108 296872079122 = 1 ∧ iter 246 2671848712097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296872079122 ↔ P 2671848712097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 296872079122 = iter 245 2671848712097 := by
  decide +kernel
/-- Cell 17 at j = 3932: u = 224419 + 3932*262144 = 1030974627, B = 593841385234, arrivals 144/258. -/
theorem cell17_arrivals :
    iter 144 593841385234 = 1 ∧ iter 258 5344572467105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593841385234 ↔ P 5344572467105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 593841385234 = iter 257 5344572467105 := by
  decide +kernel
/-- Cell 18 at j = 3932: u = 93347 + 3932*524288 = 2061593763, B = 1187478007570, arrivals 183/191. -/
theorem cell18_arrivals :
    iter 183 1187478007570 = 1 ∧ iter 191 10687302068129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187478007570 ↔ P 10687302068129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1187478007570 = iter 190 10687302068129 := by
  decide +kernel
/-- Cell 28 at j = 3932: u = 409824419 + 3932*452984832 = 1781546183843, B = 1026170601893650, arrivals 169/253. -/
theorem cell28_arrivals :
    iter 169 1026170601893650 = 1 ∧ iter 253 9235535417042849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026170601893650 ↔ P 9235535417042849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1026170601893650 = iter 252 9235535417042849 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3932: [2, 3, 4, 5, 6, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18122770 ≠ iter k 163104929 ∧
    iter k 36243730 ≠ iter k 326193569 ∧
    iter k 72485650 ≠ iter k 652370849 ∧
    iter k 144951058 ≠ iter k 1304559521 ∧
    iter k 289955602 ≠ iter k 2609600417 ∧
    iter k 4638469906 ≠ iter k 41746229153 ∧
    iter k 9277435666 ≠ iter k 83496920993 ∧
    iter k 74220597010 ≠ iter k 667985373089 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3932
