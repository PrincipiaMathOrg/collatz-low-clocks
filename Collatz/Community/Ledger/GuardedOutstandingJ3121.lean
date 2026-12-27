set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3121.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3121, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3121 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3121.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3121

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










/-- Cell 0 at j = 3121: u = 0 + 3121*2 = 6242, B = 3595474, arrivals 95/163. -/
theorem cell0_arrivals :
    iter 95 3595474 = 1 ∧ iter 163 32359265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3595474 ↔ P 32359265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3595474 = iter 162 32359265 := by
  decide +kernel
/-- Cell 1 at j = 3121: u = 1 + 3121*4 = 12485, B = 7191442, arrivals 64/153. -/
theorem cell1_arrivals :
    iter 64 7191442 = 1 ∧ iter 153 64722977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7191442 ↔ P 64722977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7191442 ≠ iter k 64722977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3121: u = 7 + 3121*8 = 24975, B = 14385682, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 14385682 = 1 ∧ iter 108 129471137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14385682 ↔ P 129471137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 2198. -/
theorem cell2_meet : iter 84 14385682 = iter 84 129471137 := by
  decide +kernel
/-- Cell 3 at j = 3121: u = 11 + 3121*16 = 49947, B = 28769554, arrivals 82/185. -/
theorem cell3_arrivals :
    iter 82 28769554 = 1 ∧ iter 185 258925985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28769554 ↔ P 258925985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28769554 ≠ iter k 258925985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3121: u = 19 + 3121*32 = 99891, B = 57537298, arrivals 202/67. -/
theorem cell4_arrivals :
    iter 202 57537298 = 1 ∧ iter 67 517835681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57537298 ↔ P 517835681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57537298 ≠ iter k 517835681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3121: u = 3 + 3121*64 = 199747, B = 115054354, arrivals 68/157. -/
theorem cell5_arrivals :
    iter 68 115054354 = 1 ∧ iter 157 1035489185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115054354 ↔ P 1035489185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115054354 ≠ iter k 1035489185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3121: u = 99 + 3121*128 = 399587, B = 230162194, arrivals 112/169. -/
theorem cell6_arrivals :
    iter 112 230162194 = 1 ∧ iter 169 2071459745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230162194 ↔ P 2071459745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 230162194 ≠ iter k 2071459745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3121: u = 35 + 3121*256 = 799011, B = 460230418, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 460230418 = 1 ∧ iter 154 4142073761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460230418 ↔ P 4142073761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 69112514. -/
theorem cell7_meet : iter 17 460230418 = iter 17 4142073761 := by
  decide +kernel
/-- Cell 8 at j = 3121: u = 419 + 3121*512 = 1598371, B = 920661778, arrivals 71/71. -/
theorem cell8_arrivals :
    iter 71 920661778 = 1 ∧ iter 71 8285956001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920661778 ↔ P 8285956001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 77768552. -/
theorem cell8_meet : iter 21 920661778 = iter 21 8285956001 := by
  decide +kernel
/-- Cell 9 at j = 3121: u = 675 + 3121*1024 = 3196579, B = 1841229586, arrivals 199/199. -/
theorem cell9_arrivals :
    iter 199 1841229586 = 1 ∧ iter 199 16571066273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1841229586 ↔ P 16571066273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 77764583. -/
theorem cell9_meet : iter 22 1841229586 = iter 22 16571066273 := by
  decide +kernel
/-- Cell 10 at j = 3121: u = 163 + 3121*2048 = 6391971, B = 3681775378, arrivals 105/154. -/
theorem cell10_arrivals :
    iter 105 3681775378 = 1 ∧ iter 154 33135978401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3681775378 ↔ P 33135978401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3681775378 ≠ iter k 33135978401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3121: u = 1187 + 3121*4096 = 12784803, B = 7364046610, arrivals 163/98. -/
theorem cell11_arrivals :
    iter 163 7364046610 = 1 ∧ iter 98 66276419489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7364046610 ↔ P 66276419489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7364046610 ≠ iter k 66276419489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3121: u = 7331 + 3121*8192 = 25574563, B = 14730948370, arrivals 118/175. -/
theorem cell12_arrivals :
    iter 118 14730948370 = 1 ∧ iter 175 132578535329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14730948370 ↔ P 132578535329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14730948370 ≠ iter k 132578535329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3121: u = 3235 + 3121*16384 = 51137699, B = 29455314706, arrivals 249/249. -/
theorem cell13_arrivals :
    iter 249 29455314706 = 1 ∧ iter 249 265097832353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29455314706 ↔ P 265097832353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 5917718. -/
theorem cell13_meet : iter 63 29455314706 = iter 63 265097832353 := by
  decide +kernel
/-- Cell 14 at j = 3121: u = 11427 + 3121*32768 = 102280355, B = 58913484562, arrivals 250/245. -/
theorem cell14_arrivals :
    iter 250 58913484562 = 1 ∧ iter 245 530221361057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58913484562 ↔ P 530221361057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58913484562 ≠ iter k 530221361057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3121: u = 27811 + 3121*131072 = 409103523, B = 235643629330, arrivals 252/179. -/
theorem cell16_arrivals :
    iter 252 235643629330 = 1 ∧ iter 179 2120792663969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235643629330 ↔ P 2120792663969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 235643629330 ≠ iter k 2120792663969 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3121: u = 224419 + 3121*262144 = 818375843, B = 471384485650, arrivals 112/164. -/
theorem cell17_arrivals :
    iter 112 471384485650 = 1 ∧ iter 164 4242460370849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471384485650 ↔ P 4242460370849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 471384485650 = iter 163 4242460370849 := by
  decide +kernel
/-- Cell 18 at j = 3121: u = 93347 + 3121*524288 = 1636396195, B = 942564208402, arrivals 254/254. -/
theorem cell18_arrivals :
    iter 254 942564208402 = 1 ∧ iter 254 8483077875617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942564208402 ↔ P 8483077875617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 136, value 81254. -/
theorem cell18_meet : iter 136 942564208402 = iter 136 8483077875617 := by
  decide +kernel
/-- Cell 28 at j = 3121: u = 409824419 + 3121*452984832 = 1414175485091, B = 814565079412498, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 814565079412498 = 1 ∧ iter 194 7331085714712481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814565079412498 ↔ P 7331085714712481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 191345074436. -/
theorem cell28_meet : iter 39 814565079412498 = iter 39 7331085714712481 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3121: [1, 3, 4, 5, 6, 10, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7191442 ≠ iter k 64722977 ∧
    iter k 28769554 ≠ iter k 258925985 ∧
    iter k 57537298 ≠ iter k 517835681 ∧
    iter k 115054354 ≠ iter k 1035489185 ∧
    iter k 230162194 ≠ iter k 2071459745 ∧
    iter k 3681775378 ≠ iter k 33135978401 ∧
    iter k 7364046610 ≠ iter k 66276419489 ∧
    iter k 14730948370 ≠ iter k 132578535329 ∧
    iter k 58913484562 ≠ iter k 530221361057 ∧
    iter k 235643629330 ≠ iter k 2120792663969 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3121
