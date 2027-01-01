set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3966.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3966, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3966 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3966.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3966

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










/-- Cell 0 at j = 3966: u = 0 + 3966*2 = 7932, B = 4568914, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4568914 = 1 ∧ iter 127 41120225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4568914 ↔ P 41120225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 3907622. -/
theorem cell0_meet : iter 24 4568914 = iter 24 41120225 := by
  decide +kernel
/-- Cell 1 at j = 3966: u = 1 + 3966*4 = 15865, B = 9138322, arrivals 74/128. -/
theorem cell1_arrivals :
    iter 74 9138322 = 1 ∧ iter 128 82244897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9138322 ↔ P 82244897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9138322 = iter 127 82244897 := by
  decide +kernel
/-- Cell 2 at j = 3966: u = 7 + 3966*8 = 31735, B = 18279442, arrivals 91/251. -/
theorem cell2_arrivals :
    iter 91 18279442 = 1 ∧ iter 251 164514977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18279442 ↔ P 164514977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 250, value 2. -/
theorem cell2_meet : iter 250 18279442 = iter 250 164514977 := by
  decide +kernel
/-- Cell 3 at j = 3966: u = 11 + 3966*16 = 63467, B = 36557074, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36557074 = 1 ∧ iter 168 329013665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36557074 ↔ P 329013665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 1550. -/
theorem cell3_meet : iter 70 36557074 = iter 70 329013665 := by
  decide +kernel
/-- Cell 4 at j = 3966: u = 19 + 3966*32 = 126931, B = 73112338, arrivals 93/169. -/
theorem cell4_arrivals :
    iter 93 73112338 = 1 ∧ iter 169 658011041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73112338 ↔ P 658011041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 73112338 = iter 168 658011041 := by
  decide +kernel
/-- Cell 5 at j = 3966: u = 3 + 3966*64 = 253827, B = 146204434, arrivals 151/78. -/
theorem cell5_arrivals :
    iter 151 146204434 = 1 ∧ iter 78 1315839905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146204434 ↔ P 1315839905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146204434 ≠ iter k 1315839905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3966: u = 99 + 3966*128 = 507747, B = 292462354, arrivals 171/125. -/
theorem cell6_arrivals :
    iter 171 292462354 = 1 ∧ iter 125 2632161185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292462354 ↔ P 2632161185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 292462354 = iter 170 2632161185 := by
  decide +kernel
/-- Cell 7 at j = 3966: u = 35 + 3966*256 = 1015331, B = 584830738, arrivals 218/218. -/
theorem cell7_arrivals :
    iter 218 584830738 = 1 ∧ iter 218 5263476641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584830738 ↔ P 5263476641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 1854623. -/
theorem cell7_meet : iter 40 584830738 = iter 40 5263476641 := by
  decide +kernel
/-- Cell 8 at j = 3966: u = 419 + 3966*512 = 2031011, B = 1169862418, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1169862418 = 1 ∧ iter 173 10528761761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169862418 ↔ P 10528761761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 131758130. -/
theorem cell8_meet : iter 19 1169862418 = iter 19 10528761761 := by
  decide +kernel
/-- Cell 9 at j = 3966: u = 675 + 3966*1024 = 4061859, B = 2339630866, arrivals 201/174. -/
theorem cell9_arrivals :
    iter 201 2339630866 = 1 ∧ iter 174 21056677793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2339630866 ↔ P 21056677793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2339630866 ≠ iter k 21056677793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3966: u = 163 + 3966*2048 = 8122531, B = 4678577938, arrivals 164/137. -/
theorem cell10_arrivals :
    iter 164 4678577938 = 1 ∧ iter 137 42107201441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4678577938 ↔ P 42107201441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4678577938 ≠ iter k 42107201441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3966: u = 1187 + 3966*4096 = 16245923, B = 9357651730, arrivals 84/138. -/
theorem cell11_arrivals :
    iter 84 9357651730 = 1 ∧ iter 138 84218865569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9357651730 ↔ P 84218865569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 9357651730 = iter 137 84218865569 := by
  decide +kernel
/-- Cell 12 at j = 3966: u = 7331 + 3966*8192 = 32496803, B = 18718158610, arrivals 177/261. -/
theorem cell12_arrivals :
    iter 177 18718158610 = 1 ∧ iter 261 168463427489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18718158610 ↔ P 168463427489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 260, value 2. -/
theorem cell12_meet : iter 260 18718158610 = iter 260 168463427489 := by
  decide +kernel
/-- Cell 13 at j = 3966: u = 3235 + 3966*16384 = 64982179, B = 37429735186, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 37429735186 = 1 ∧ iter 124 336867616673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37429735186 ↔ P 336867616673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 1140783851. -/
theorem cell13_meet : iter 51 37429735186 = iter 51 336867616673 := by
  decide +kernel
/-- Cell 14 at j = 3966: u = 11427 + 3966*32768 = 129969315, B = 74862325522, arrivals 141/179. -/
theorem cell14_arrivals :
    iter 141 74862325522 = 1 ∧ iter 179 673760929697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74862325522 ↔ P 673760929697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 74862325522 = iter 178 673760929697 := by
  decide +kernel
/-- Cell 16 at j = 3966: u = 27811 + 3966*131072 = 519859363, B = 299438993170, arrivals 124/208. -/
theorem cell16_arrivals :
    iter 124 299438993170 = 1 ∧ iter 208 2694950938529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299438993170 ↔ P 2694950938529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 299438993170 = iter 207 2694950938529 := by
  decide +kernel
/-- Cell 17 at j = 3966: u = 224419 + 3966*262144 = 1039887523, B = 598975213330, arrivals 136/266. -/
theorem cell17_arrivals :
    iter 136 598975213330 = 1 ∧ iter 266 5390776919969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598975213330 ↔ P 5390776919969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 598975213330 = iter 265 5390776919969 := by
  decide +kernel
/-- Cell 18 at j = 3966: u = 93347 + 3966*524288 = 2079419555, B = 1197745663762, arrivals 145/159. -/
theorem cell18_arrivals :
    iter 145 1197745663762 = 1 ∧ iter 159 10779710973857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197745663762 ↔ P 10779710973857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 1197745663762 = iter 158 10779710973857 := by
  decide +kernel
/-- Cell 28 at j = 3966: u = 409824419 + 3966*452984832 = 1796947668131, B = 1035041856843538, arrivals 188/272. -/
theorem cell28_arrivals :
    iter 188 1035041856843538 = 1 ∧ iter 272 9315376711591841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035041856843538 ↔ P 9315376711591841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1035041856843538 = iter 271 9315376711591841 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3966: [5, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 146204434 ≠ iter k 1315839905 ∧
    iter k 2339630866 ≠ iter k 21056677793 ∧
    iter k 4678577938 ≠ iter k 42107201441 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3966
