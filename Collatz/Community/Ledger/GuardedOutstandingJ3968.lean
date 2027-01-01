set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3968.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3968, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3968 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3968.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3968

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










/-- Cell 0 at j = 3968: u = 0 + 3968*2 = 7936, B = 4571218, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 4571218 = 1 ∧ iter 165 41140961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4571218 ↔ P 41140961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 104492. -/
theorem cell0_meet : iter 53 4571218 = iter 53 41140961 := by
  decide +kernel
/-- Cell 1 at j = 3968: u = 1 + 3968*4 = 15873, B = 9142930, arrivals 147/155. -/
theorem cell1_arrivals :
    iter 147 9142930 = 1 ∧ iter 155 82286369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9142930 ↔ P 82286369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9142930 = iter 154 82286369 := by
  decide +kernel
/-- Cell 2 at j = 3968: u = 7 + 3968*8 = 31751, B = 18288658, arrivals 59/91. -/
theorem cell2_arrivals :
    iter 59 18288658 = 1 ∧ iter 91 164597921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18288658 ↔ P 164597921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 2. -/
theorem cell2_meet : iter 90 18288658 = iter 90 164597921 := by
  decide +kernel
/-- Cell 3 at j = 3968: u = 11 + 3968*16 = 63499, B = 36575506, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 36575506 = 1 ∧ iter 157 329179553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36575506 ↔ P 329179553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 4634315. -/
theorem cell3_meet : iter 22 36575506 = iter 22 329179553 := by
  decide +kernel
/-- Cell 4 at j = 3968: u = 19 + 3968*32 = 126995, B = 73149202, arrivals 93/169. -/
theorem cell4_arrivals :
    iter 93 73149202 = 1 ∧ iter 169 658342817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73149202 ↔ P 658342817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 73149202 = iter 168 658342817 := by
  decide +kernel
/-- Cell 5 at j = 3968: u = 3 + 3968*64 = 253955, B = 146278162, arrivals 132/170. -/
theorem cell5_arrivals :
    iter 132 146278162 = 1 ∧ iter 170 1316503457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146278162 ↔ P 1316503457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 146278162 = iter 169 1316503457 := by
  decide +kernel
/-- Cell 6 at j = 3968: u = 99 + 3968*128 = 508003, B = 292609810, arrivals 152/217. -/
theorem cell6_arrivals :
    iter 152 292609810 = 1 ∧ iter 217 2633488289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292609810 ↔ P 2633488289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 292609810 ≠ iter k 2633488289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3968: u = 35 + 3968*256 = 1015843, B = 585125650, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 585125650 = 1 ∧ iter 153 5266130849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585125650 ↔ P 5266130849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58578635. -/
theorem cell7_meet : iter 16 585125650 = iter 16 5266130849 := by
  decide +kernel
/-- Cell 8 at j = 3968: u = 419 + 3968*512 = 2032035, B = 1170452242, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1170452242 = 1 ∧ iter 154 10534070177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170452242 ↔ P 10534070177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 87883040. -/
theorem cell8_meet : iter 18 1170452242 = iter 18 10534070177 := by
  decide +kernel
/-- Cell 9 at j = 3968: u = 675 + 3968*1024 = 4063907, B = 2340810514, arrivals 239/182. -/
theorem cell9_arrivals :
    iter 239 2340810514 = 1 ∧ iter 182 21067294625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2340810514 ↔ P 21067294625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2340810514 ≠ iter k 21067294625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3968: u = 163 + 3968*2048 = 8126627, B = 4680937234, arrivals 156/240. -/
theorem cell10_arrivals :
    iter 156 4680937234 = 1 ∧ iter 240 42128435105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4680937234 ↔ P 42128435105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4680937234 = iter 239 42128435105 := by
  decide +kernel
/-- Cell 11 at j = 3968: u = 1187 + 3968*4096 = 16254115, B = 9362370322, arrivals 138/241. -/
theorem cell11_arrivals :
    iter 138 9362370322 = 1 ∧ iter 241 84261332897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9362370322 ↔ P 84261332897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9362370322 ≠ iter k 84261332897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3968: u = 7331 + 3968*8192 = 32513187, B = 18727595794, arrivals 158/120. -/
theorem cell12_arrivals :
    iter 158 18727595794 = 1 ∧ iter 120 168548362145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18727595794 ↔ P 168548362145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18727595794 = iter 157 168548362145 := by
  decide +kernel
/-- Cell 13 at j = 3968: u = 3235 + 3968*16384 = 65014947, B = 37448609554, arrivals 167/154. -/
theorem cell13_arrivals :
    iter 167 37448609554 = 1 ∧ iter 154 337037485985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37448609554 ↔ P 337037485985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37448609554 ≠ iter k 337037485985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3968: u = 11427 + 3968*32768 = 130034851, B = 74900074258, arrivals 244/187. -/
theorem cell14_arrivals :
    iter 244 74900074258 = 1 ∧ iter 187 674100668321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74900074258 ↔ P 674100668321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74900074258 ≠ iter k 674100668321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3968: u = 27811 + 3968*131072 = 520121507, B = 299589988114, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 299589988114 = 1 ∧ iter 181 2696309893025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299589988114 ↔ P 2696309893025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 93, value 268112. -/
theorem cell16_meet : iter 93 299589988114 = iter 93 2696309893025 := by
  decide +kernel
/-- Cell 17 at j = 3968: u = 224419 + 3968*262144 = 1040411811, B = 599277203218, arrivals 144/163. -/
theorem cell17_arrivals :
    iter 144 599277203218 = 1 ∧ iter 163 5393494828961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599277203218 ↔ P 5393494828961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 599277203218 ≠ iter k 5393494828961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3968: u = 93347 + 3968*524288 = 2080468131, B = 1198349643538, arrivals 172/175. -/
theorem cell18_arrivals :
    iter 172 1198349643538 = 1 ∧ iter 175 10785146791841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198349643538 ↔ P 10785146791841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1198349643538 ≠ iter k 10785146791841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3968: u = 409824419 + 3968*452984832 = 1797853637795, B = 1035563695370002, arrivals 196/234. -/
theorem cell28_arrivals :
    iter 196 1035563695370002 = 1 ∧ iter 234 9320073258330017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035563695370002 ↔ P 9320073258330017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1035563695370002 = iter 233 9320073258330017 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3968: [6, 9, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 292609810 ≠ iter k 2633488289 ∧
    iter k 2340810514 ≠ iter k 21067294625 ∧
    iter k 9362370322 ≠ iter k 84261332897 ∧
    iter k 37448609554 ≠ iter k 337037485985 ∧
    iter k 74900074258 ≠ iter k 674100668321 ∧
    iter k 599277203218 ≠ iter k 5393494828961 ∧
    iter k 1198349643538 ≠ iter k 10785146791841 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3968
