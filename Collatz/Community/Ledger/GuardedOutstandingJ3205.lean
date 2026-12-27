set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3205.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3205, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3205 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3205.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3205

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










/-- Cell 0 at j = 3205: u = 0 + 3205*2 = 6410, B = 3692242, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 3692242 = 1 ∧ iter 152 33230177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3692242 ↔ P 33230177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 70, value 470. -/
theorem cell0_meet : iter 70 3692242 = iter 70 33230177 := by
  decide +kernel
/-- Cell 1 at j = 3205: u = 1 + 3205*4 = 12821, B = 7384978, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 7384978 = 1 ∧ iter 153 66464801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7384978 ↔ P 66464801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 3341. -/
theorem cell1_meet : iter 65 7384978 = iter 65 66464801 := by
  decide +kernel
/-- Cell 2 at j = 3205: u = 7 + 3205*8 = 25647, B = 14772754, arrivals 135/200. -/
theorem cell2_arrivals :
    iter 135 14772754 = 1 ∧ iter 200 132954785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14772754 ↔ P 132954785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14772754 ≠ iter k 132954785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3205: u = 11 + 3205*16 = 51291, B = 29543698, arrivals 201/201. -/
theorem cell3_arrivals :
    iter 201 29543698 = 1 ∧ iter 201 265893281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29543698 ↔ P 265893281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 2105633. -/
theorem cell3_meet : iter 26 29543698 = iter 26 265893281 := by
  decide +kernel
/-- Cell 4 at j = 3205: u = 19 + 3205*32 = 102579, B = 59085586, arrivals 129/175. -/
theorem cell4_arrivals :
    iter 129 59085586 = 1 ∧ iter 175 531770273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59085586 ↔ P 531770273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 59085586 = iter 174 531770273 := by
  decide +kernel
/-- Cell 5 at j = 3205: u = 3 + 3205*64 = 205123, B = 118150930, arrivals 184/176. -/
theorem cell5_arrivals :
    iter 184 118150930 = 1 ∧ iter 176 1063358369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118150930 ↔ P 1063358369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 118150930 = iter 183 1063358369 := by
  decide +kernel
/-- Cell 6 at j = 3205: u = 99 + 3205*128 = 410339, B = 236355346, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 236355346 = 1 ∧ iter 158 2127198113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236355346 ↔ P 2127198113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 66701. -/
theorem cell6_meet : iter 53 236355346 = iter 53 2127198113 := by
  decide +kernel
/-- Cell 7 at j = 3205: u = 35 + 3205*256 = 820515, B = 472616722, arrivals 186/159. -/
theorem cell7_arrivals :
    iter 186 472616722 = 1 ∧ iter 159 4253550497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472616722 ↔ P 4253550497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 472616722 ≠ iter k 4253550497 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3205: u = 419 + 3205*512 = 1641379, B = 945434386, arrivals 117/133. -/
theorem cell8_arrivals :
    iter 117 945434386 = 1 ∧ iter 133 8508909473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945434386 ↔ P 8508909473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 945434386 = iter 132 8508909473 := by
  decide +kernel
/-- Cell 9 at j = 3205: u = 675 + 3205*1024 = 3282595, B = 1890774802, arrivals 118/202. -/
theorem cell9_arrivals :
    iter 118 1890774802 = 1 ∧ iter 202 17016973217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1890774802 ↔ P 17016973217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 201, value 2. -/
theorem cell9_meet : iter 201 1890774802 = iter 201 17016973217 := by
  decide +kernel
/-- Cell 10 at j = 3205: u = 163 + 3205*2048 = 6564003, B = 3780865810, arrivals 119/192. -/
theorem cell10_arrivals :
    iter 119 3780865810 = 1 ∧ iter 192 34027792289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3780865810 ↔ P 34027792289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3780865810 ≠ iter k 34027792289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3205: u = 1187 + 3205*4096 = 13128867, B = 7562227474, arrivals 155/190. -/
theorem cell11_arrivals :
    iter 155 7562227474 = 1 ∧ iter 190 68060047265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7562227474 ↔ P 68060047265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7562227474 ≠ iter k 68060047265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3205: u = 7331 + 3205*8192 = 26262691, B = 15127310098, arrivals 107/237. -/
theorem cell12_arrivals :
    iter 107 15127310098 = 1 ∧ iter 237 136145790881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15127310098 ↔ P 136145790881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 236, value 2. -/
theorem cell12_meet : iter 236 15127310098 = iter 236 136145790881 := by
  decide +kernel
/-- Cell 13 at j = 3205: u = 3235 + 3205*16384 = 52513955, B = 30248038162, arrivals 157/138. -/
theorem cell13_arrivals :
    iter 157 30248038162 = 1 ∧ iter 138 272232343457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30248038162 ↔ P 272232343457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30248038162 ≠ iter k 272232343457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3205: u = 11427 + 3205*32768 = 105032867, B = 60498931474, arrivals 158/166. -/
theorem cell14_arrivals :
    iter 158 60498931474 = 1 ∧ iter 166 544490383265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60498931474 ↔ P 544490383265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 60498931474 = iter 165 544490383265 := by
  decide +kernel
/-- Cell 16 at j = 3205: u = 27811 + 3205*131072 = 420113571, B = 241985416978, arrivals 176/195. -/
theorem cell16_arrivals :
    iter 176 241985416978 = 1 ∧ iter 195 2177868752801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241985416978 ↔ P 2177868752801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 241985416978 ≠ iter k 2177868752801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3205: u = 224419 + 3205*262144 = 840395939, B = 484068060946, arrivals 188/234. -/
theorem cell17_arrivals :
    iter 188 484068060946 = 1 ∧ iter 234 4356612548513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484068060946 ↔ P 4356612548513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 484068060946 = iter 233 4356612548513 := by
  decide +kernel
/-- Cell 18 at j = 3205: u = 93347 + 3205*524288 = 1680436387, B = 967931358994, arrivals 159/143. -/
theorem cell18_arrivals :
    iter 159 967931358994 = 1 ∧ iter 143 8711382230945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967931358994 ↔ P 8711382230945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 967931358994 = iter 158 8711382230945 := by
  decide +kernel
/-- Cell 28 at j = 3205: u = 409824419 + 3205*452984832 = 1452226210979, B = 836482297523986, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 836482297523986 = 1 ∧ iter 202 7528340677715873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836482297523986 ↔ P 7528340677715873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 492343805. -/
theorem cell28_meet : iter 73 836482297523986 = iter 73 7528340677715873 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3205: [2, 7, 10, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14772754 ≠ iter k 132954785 ∧
    iter k 472616722 ≠ iter k 4253550497 ∧
    iter k 3780865810 ≠ iter k 34027792289 ∧
    iter k 7562227474 ≠ iter k 68060047265 ∧
    iter k 30248038162 ≠ iter k 272232343457 ∧
    iter k 241985416978 ≠ iter k 2177868752801 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3205
