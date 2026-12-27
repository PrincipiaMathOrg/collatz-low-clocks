set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3146.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3146, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3146 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3146.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3146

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










/-- Cell 0 at j = 3146: u = 0 + 3146*2 = 6292, B = 3624274, arrivals 87/98. -/
theorem cell0_arrivals :
    iter 87 3624274 = 1 ∧ iter 98 32618465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3624274 ↔ P 32618465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3624274 ≠ iter k 32618465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3146: u = 1 + 3146*4 = 12585, B = 7249042, arrivals 134/64. -/
theorem cell1_arrivals :
    iter 134 7249042 = 1 ∧ iter 64 65241377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7249042 ↔ P 65241377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7249042 = iter 133 65241377 := by
  decide +kernel
/-- Cell 2 at j = 3146: u = 7 + 3146*8 = 25175, B = 14500882, arrivals 108/154. -/
theorem cell2_arrivals :
    iter 108 14500882 = 1 ∧ iter 154 130507937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14500882 ↔ P 130507937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14500882 = iter 153 130507937 := by
  decide +kernel
/-- Cell 3 at j = 3146: u = 11 + 3146*16 = 50347, B = 28999954, arrivals 109/163. -/
theorem cell3_arrivals :
    iter 109 28999954 = 1 ∧ iter 163 260999585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28999954 ↔ P 260999585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 28999954 = iter 162 260999585 := by
  decide +kernel
/-- Cell 4 at j = 3146: u = 19 + 3146*32 = 100691, B = 57998098, arrivals 67/175. -/
theorem cell4_arrivals :
    iter 67 57998098 = 1 ∧ iter 175 521982881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57998098 ↔ P 521982881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 57998098 = iter 174 521982881 := by
  decide +kernel
/-- Cell 5 at j = 3146: u = 3 + 3146*64 = 201347, B = 115975954, arrivals 103/157. -/
theorem cell5_arrivals :
    iter 103 115975954 = 1 ∧ iter 157 1043783585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115975954 ↔ P 1043783585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 115975954 = iter 156 1043783585 := by
  decide +kernel
/-- Cell 6 at j = 3146: u = 99 + 3146*128 = 402787, B = 232005394, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 232005394 = 1 ∧ iter 139 2088048545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232005394 ↔ P 2088048545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 101. -/
theorem cell6_meet : iter 121 232005394 = iter 121 2088048545 := by
  decide +kernel
/-- Cell 7 at j = 3146: u = 35 + 3146*256 = 805411, B = 463916818, arrivals 167/70. -/
theorem cell7_arrivals :
    iter 167 463916818 = 1 ∧ iter 70 4175251361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463916818 ↔ P 4175251361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 463916818 ≠ iter k 4175251361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3146: u = 419 + 3146*512 = 1611171, B = 928034578, arrivals 141/106. -/
theorem cell8_arrivals :
    iter 141 928034578 = 1 ∧ iter 106 8352311201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928034578 ↔ P 8352311201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 928034578 ≠ iter k 8352311201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3146: u = 675 + 3146*1024 = 3222179, B = 1855975186, arrivals 169/142. -/
theorem cell9_arrivals :
    iter 169 1855975186 = 1 ∧ iter 142 16703776673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855975186 ↔ P 16703776673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1855975186 ≠ iter k 16703776673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3146: u = 163 + 3146*2048 = 6443171, B = 3711266578, arrivals 162/143. -/
theorem cell10_arrivals :
    iter 162 3711266578 = 1 ∧ iter 143 33401399201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3711266578 ↔ P 33401399201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3711266578 ≠ iter k 33401399201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3146: u = 1187 + 3146*4096 = 12887203, B = 7423029010, arrivals 239/106. -/
theorem cell11_arrivals :
    iter 239 7423029010 = 1 ∧ iter 106 66807261089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7423029010 ↔ P 66807261089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7423029010 ≠ iter k 66807261089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3146: u = 7331 + 3146*8192 = 25779363, B = 14848913170, arrivals 107/248. -/
theorem cell12_arrivals :
    iter 107 14848913170 = 1 ∧ iter 248 133640218529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14848913170 ↔ P 133640218529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14848913170 ≠ iter k 133640218529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3146: u = 3235 + 3146*16384 = 51547299, B = 29691244306, arrivals 76/165. -/
theorem cell13_arrivals :
    iter 76 29691244306 = 1 ∧ iter 165 267221198753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29691244306 ↔ P 267221198753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29691244306 ≠ iter k 267221198753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3146: u = 11427 + 3146*32768 = 103099555, B = 59385343762, arrivals 250/166. -/
theorem cell14_arrivals :
    iter 250 59385343762 = 1 ∧ iter 166 534468093857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59385343762 ↔ P 534468093857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 59385343762 = iter 249 534468093857 := by
  decide +kernel
/-- Cell 16 at j = 3146: u = 27811 + 3146*131072 = 412380323, B = 237531066130, arrivals 114/168. -/
theorem cell16_arrivals :
    iter 114 237531066130 = 1 ∧ iter 168 2137779595169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237531066130 ↔ P 2137779595169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 237531066130 = iter 167 2137779595169 := by
  decide +kernel
/-- Cell 17 at j = 3146: u = 224419 + 3146*262144 = 824929443, B = 475159359250, arrivals 150/169. -/
theorem cell17_arrivals :
    iter 150 475159359250 = 1 ∧ iter 169 4276434233249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475159359250 ↔ P 4276434233249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 475159359250 ≠ iter k 4276434233249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3146: u = 93347 + 3146*524288 = 1649503395, B = 950113955602, arrivals 178/227. -/
theorem cell18_arrivals :
    iter 178 950113955602 = 1 ∧ iter 227 8551025600417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950113955602 ↔ P 8551025600417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 950113955602 ≠ iter k 8551025600417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3146: u = 409824419 + 3146*452984832 = 1425500105891, B = 821088060993298, arrivals 259/324. -/
theorem cell28_arrivals :
    iter 259 821088060993298 = 1 ∧ iter 324 7389792548939681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821088060993298 ↔ P 7389792548939681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 821088060993298 ≠ iter k 7389792548939681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3146: [0, 7, 8, 9, 10, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3624274 ≠ iter k 32618465 ∧
    iter k 463916818 ≠ iter k 4175251361 ∧
    iter k 928034578 ≠ iter k 8352311201 ∧
    iter k 1855975186 ≠ iter k 16703776673 ∧
    iter k 3711266578 ≠ iter k 33401399201 ∧
    iter k 7423029010 ≠ iter k 66807261089 ∧
    iter k 14848913170 ≠ iter k 133640218529 ∧
    iter k 29691244306 ≠ iter k 267221198753 ∧
    iter k 475159359250 ≠ iter k 4276434233249 ∧
    iter k 950113955602 ≠ iter k 8551025600417 ∧
    iter k 821088060993298 ≠ iter k 7389792548939681 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3146
