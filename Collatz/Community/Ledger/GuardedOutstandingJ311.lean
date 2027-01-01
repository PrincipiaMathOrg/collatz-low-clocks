set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 311.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 311, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 311 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 311.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ311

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










/-- Cell 0 at j = 311: u = 0 + 311*2 = 622, B = 358354, arrivals 155/55. -/
theorem cell0_arrivals :
    iter 155 358354 = 1 ∧ iter 55 3225185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358354 ↔ P 3225185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 358354 = iter 154 3225185 := by
  decide +kernel
/-- Cell 1 at j = 311: u = 1 + 311*4 = 1245, B = 717202, arrivals 110/56. -/
theorem cell1_arrivals :
    iter 110 717202 = 1 ∧ iter 56 6454817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717202 ↔ P 6454817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 717202 = iter 109 6454817 := by
  decide +kernel
/-- Cell 2 at j = 311: u = 7 + 311*8 = 2495, B = 1437202, arrivals 84/73. -/
theorem cell2_arrivals :
    iter 84 1437202 = 1 ∧ iter 73 12934817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1437202 ↔ P 12934817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1437202 ≠ iter k 12934817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 311: u = 11 + 311*16 = 4987, B = 2872594, arrivals 139/101. -/
theorem cell3_arrivals :
    iter 139 2872594 = 1 ∧ iter 101 25853345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2872594 ↔ P 25853345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 2872594 = iter 138 25853345 := by
  decide +kernel
/-- Cell 4 at j = 311: u = 19 + 311*32 = 9971, B = 5743378, arrivals 56/121. -/
theorem cell4_arrivals :
    iter 56 5743378 = 1 ∧ iter 121 51690401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5743378 ↔ P 51690401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5743378 ≠ iter k 51690401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 311: u = 3 + 311*64 = 19907, B = 11466514, arrivals 160/133. -/
theorem cell5_arrivals :
    iter 160 11466514 = 1 ∧ iter 133 103198625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11466514 ↔ P 103198625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11466514 ≠ iter k 103198625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 311: u = 99 + 311*128 = 39907, B = 22986514, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 22986514 = 1 ∧ iter 134 206878625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22986514 ↔ P 206878625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 518366. -/
theorem cell6_meet : iter 34 22986514 = iter 34 206878625 := by
  decide +kernel
/-- Cell 7 at j = 311: u = 35 + 311*256 = 79651, B = 45879058, arrivals 97/162. -/
theorem cell7_arrivals :
    iter 97 45879058 = 1 ∧ iter 162 412911521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45879058 ↔ P 412911521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 45879058 ≠ iter k 412911521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 311: u = 419 + 311*512 = 159651, B = 91959058, arrivals 87/144. -/
theorem cell8_arrivals :
    iter 87 91959058 = 1 ∧ iter 144 827631521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91959058 ↔ P 827631521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 91959058 ≠ iter k 827631521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 311: u = 675 + 311*1024 = 319139, B = 183824146, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 183824146 = 1 ∧ iter 126 1654417313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183824146 ↔ P 1654417313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 1940960. -/
theorem cell9_meet : iter 24 183824146 = iter 24 1654417313 := by
  decide +kernel
/-- Cell 10 at j = 311: u = 163 + 311*2048 = 637091, B = 366964498, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 366964498 = 1 ∧ iter 146 3302680481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366964498 ↔ P 3302680481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 368210. -/
theorem cell10_meet : iter 48 366964498 = iter 48 3302680481 := by
  decide +kernel
/-- Cell 11 at j = 311: u = 1187 + 311*4096 = 1275043, B = 734424850, arrivals 174/147. -/
theorem cell11_arrivals :
    iter 174 734424850 = 1 ∧ iter 147 6609823649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734424850 ↔ P 6609823649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 734424850 ≠ iter k 6609823649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 311: u = 7331 + 311*8192 = 2555043, B = 1471704850, arrivals 94/129. -/
theorem cell12_arrivals :
    iter 94 1471704850 = 1 ∧ iter 129 13245343649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1471704850 ↔ P 13245343649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1471704850 ≠ iter k 13245343649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 311: u = 3235 + 311*16384 = 5098659, B = 2936827666, arrivals 114/141. -/
theorem cell13_arrivals :
    iter 114 2936827666 = 1 ∧ iter 141 26431448993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2936827666 ↔ P 26431448993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2936827666 ≠ iter k 26431448993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 311: u = 11427 + 311*32768 = 10202275, B = 5876510482, arrivals 142/131. -/
theorem cell14_arrivals :
    iter 142 5876510482 = 1 ∧ iter 131 52888594337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5876510482 ↔ P 52888594337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5876510482 ≠ iter k 52888594337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 311: u = 27811 + 311*131072 = 40791203, B = 23495733010, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 23495733010 = 1 ∧ iter 117 211461597089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23495733010 ↔ P 211461597089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 26165360. -/
theorem cell16_meet : iter 32 23495733010 = iter 32 211461597089 := by
  decide +kernel
/-- Cell 17 at j = 311: u = 224419 + 311*262144 = 81751203, B = 47088693010, arrivals 218/172. -/
theorem cell17_arrivals :
    iter 218 47088693010 = 1 ∧ iter 172 423798237089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47088693010 ↔ P 423798237089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 47088693010 = iter 217 423798237089 := by
  decide +kernel
/-- Cell 18 at j = 311: u = 93347 + 311*524288 = 163146915, B = 93972623122, arrivals 108/119. -/
theorem cell18_arrivals :
    iter 108 93972623122 = 1 ∧ iter 119 845753608097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93972623122 ↔ P 845753608097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 93972623122 ≠ iter k 845753608097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 311: u = 409824419 + 311*452984832 = 141288107171, B = 81381949730578, arrivals 154/154. -/
theorem cell28_arrivals :
    iter 154 81381949730578 = 1 ∧ iter 154 732437547575201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81381949730578 ↔ P 732437547575201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 2016245396. -/
theorem cell28_meet : iter 47 81381949730578 = iter 47 732437547575201 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 311: [2, 4, 5, 7, 8, 11, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1437202 ≠ iter k 12934817 ∧
    iter k 5743378 ≠ iter k 51690401 ∧
    iter k 11466514 ≠ iter k 103198625 ∧
    iter k 45879058 ≠ iter k 412911521 ∧
    iter k 91959058 ≠ iter k 827631521 ∧
    iter k 734424850 ≠ iter k 6609823649 ∧
    iter k 1471704850 ≠ iter k 13245343649 ∧
    iter k 2936827666 ≠ iter k 26431448993 ∧
    iter k 5876510482 ≠ iter k 52888594337 ∧
    iter k 93972623122 ≠ iter k 845753608097 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ311
