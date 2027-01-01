set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4081.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4081, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4081 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4081.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4081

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










/-- Cell 0 at j = 4081: u = 0 + 4081*2 = 8162, B = 4701394, arrivals 146/146. -/
theorem cell0_arrivals :
    iter 146 4701394 = 1 ∧ iter 146 42312545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4701394 ↔ P 42312545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 226433. -/
theorem cell0_meet : iter 44 4701394 = iter 44 42312545 := by
  decide +kernel
/-- Cell 1 at j = 4081: u = 1 + 4081*4 = 16325, B = 9403282, arrivals 109/101. -/
theorem cell1_arrivals :
    iter 109 9403282 = 1 ∧ iter 101 84629537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9403282 ↔ P 84629537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 9403282 = iter 108 84629537 := by
  decide +kernel
/-- Cell 2 at j = 4081: u = 7 + 4081*8 = 32655, B = 18809362, arrivals 75/91. -/
theorem cell2_arrivals :
    iter 75 18809362 = 1 ∧ iter 91 169284257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18809362 ↔ P 169284257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 2. -/
theorem cell2_meet : iter 90 18809362 = iter 90 169284257 := by
  decide +kernel
/-- Cell 3 at j = 4081: u = 11 + 4081*16 = 65307, B = 37616914, arrivals 149/138. -/
theorem cell3_arrivals :
    iter 149 37616914 = 1 ∧ iter 138 338552225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37616914 ↔ P 338552225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37616914 ≠ iter k 338552225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4081: u = 19 + 4081*32 = 130611, B = 75232018, arrivals 93/93. -/
theorem cell4_arrivals :
    iter 93 75232018 = 1 ∧ iter 93 677088161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75232018 ↔ P 677088161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 6032162. -/
theorem cell4_meet : iter 29 75232018 = iter 29 677088161 := by
  decide +kernel
/-- Cell 5 at j = 4081: u = 3 + 4081*64 = 261187, B = 150443794, arrivals 124/94. -/
theorem cell5_arrivals :
    iter 124 150443794 = 1 ∧ iter 94 1353994145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150443794 ↔ P 1353994145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 150443794 = iter 123 1353994145 := by
  decide +kernel
/-- Cell 6 at j = 4081: u = 99 + 4081*128 = 522467, B = 300941074, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 300941074 = 1 ∧ iter 152 2708469665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300941074 ↔ P 2708469665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 119294. -/
theorem cell6_meet : iter 43 300941074 = iter 43 2708469665 := by
  decide +kernel
/-- Cell 7 at j = 4081: u = 35 + 4081*256 = 1044771, B = 601788178, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 601788178 = 1 ∧ iter 153 5416093601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601788178 ↔ P 5416093601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 90370154. -/
theorem cell7_meet : iter 17 601788178 = iter 17 5416093601 := by
  decide +kernel
/-- Cell 8 at j = 4081: u = 419 + 4081*512 = 2089891, B = 1203777298, arrivals 219/219. -/
theorem cell8_arrivals :
    iter 219 1203777298 = 1 ∧ iter 219 10833995681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203777298 ↔ P 10833995681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 101683397. -/
theorem cell8_meet : iter 21 1203777298 = iter 21 10833995681 := by
  decide +kernel
/-- Cell 9 at j = 4081: u = 675 + 4081*1024 = 4179619, B = 2407460626, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2407460626 = 1 ∧ iter 182 21667145633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2407460626 ↔ P 21667145633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 101679428. -/
theorem cell9_meet : iter 22 2407460626 = iter 22 21667145633 := by
  decide +kernel
/-- Cell 10 at j = 4081: u = 163 + 4081*2048 = 8358051, B = 4814237458, arrivals 129/240. -/
theorem cell10_arrivals :
    iter 129 4814237458 = 1 ∧ iter 240 43328137121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4814237458 ↔ P 43328137121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4814237458 ≠ iter k 43328137121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4081: u = 1187 + 4081*4096 = 16716963, B = 9628970770, arrivals 130/157. -/
theorem cell11_arrivals :
    iter 130 9628970770 = 1 ∧ iter 157 86660736929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9628970770 ↔ P 86660736929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9628970770 ≠ iter k 86660736929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4081: u = 7331 + 4081*8192 = 33438883, B = 19260796690, arrivals 131/204. -/
theorem cell12_arrivals :
    iter 131 19260796690 = 1 ∧ iter 204 173347170209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19260796690 ↔ P 173347170209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19260796690 ≠ iter k 173347170209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4081: u = 3235 + 4081*16384 = 66866339, B = 38515011346, arrivals 205/148. -/
theorem cell13_arrivals :
    iter 205 38515011346 = 1 ∧ iter 148 346635102113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38515011346 ↔ P 346635102113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38515011346 ≠ iter k 346635102113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4081: u = 11427 + 4081*32768 = 133737635, B = 77032877842, arrivals 149/187. -/
theorem cell14_arrivals :
    iter 149 77032877842 = 1 ∧ iter 187 693295900577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77032877842 ↔ P 693295900577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 77032877842 = iter 186 693295900577 := by
  decide +kernel
/-- Cell 16 at j = 4081: u = 27811 + 4081*131072 = 534932643, B = 308121202450, arrivals 162/208. -/
theorem cell16_arrivals :
    iter 162 308121202450 = 1 ∧ iter 208 2773090822049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308121202450 ↔ P 2773090822049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 308121202450 = iter 207 2773090822049 := by
  decide +kernel
/-- Cell 17 at j = 4081: u = 224419 + 4081*262144 = 1070034083, B = 616339631890, arrivals 209/209. -/
theorem cell17_arrivals :
    iter 209 616339631890 = 1 ∧ iter 209 5547056687009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616339631890 ↔ P 5547056687009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 38, value 96520673. -/
theorem cell17_meet : iter 38 616339631890 = iter 38 5547056687009 := by
  decide +kernel
/-- Cell 18 at j = 4081: u = 93347 + 4081*524288 = 2139712675, B = 1232474500882, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1232474500882 = 1 ∧ iter 210 11092270507937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232474500882 ↔ P 11092270507937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 2873. -/
theorem cell18_meet : iter 100 1232474500882 = iter 100 11092270507937 := by
  decide +kernel
/-- Cell 28 at j = 4081: u = 409824419 + 4081*452984832 = 1849040923811, B = 1065047572115218, arrivals 215/161. -/
theorem cell28_arrivals :
    iter 215 1065047572115218 = 1 ∧ iter 161 9585428149036961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065047572115218 ↔ P 9585428149036961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1065047572115218 = iter 214 9585428149036961 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4081: [3, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37616914 ≠ iter k 338552225 ∧
    iter k 4814237458 ≠ iter k 43328137121 ∧
    iter k 9628970770 ≠ iter k 86660736929 ∧
    iter k 19260796690 ≠ iter k 173347170209 ∧
    iter k 38515011346 ≠ iter k 346635102113 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4081
