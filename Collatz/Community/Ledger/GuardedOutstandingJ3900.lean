set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3900.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3900, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3900 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3900.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3900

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










/-- Cell 0 at j = 3900: u = 0 + 3900*2 = 7800, B = 4492882, arrivals 76/119. -/
theorem cell0_arrivals :
    iter 76 4492882 = 1 ∧ iter 119 40435937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4492882 ↔ P 40435937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4492882 ≠ iter k 40435937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3900: u = 1 + 3900*4 = 15601, B = 8986258, arrivals 109/150. -/
theorem cell1_arrivals :
    iter 109 8986258 = 1 ∧ iter 150 80876321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8986258 ↔ P 80876321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8986258 ≠ iter k 80876321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3900: u = 7 + 3900*8 = 31207, B = 17975314, arrivals 110/178. -/
theorem cell2_arrivals :
    iter 110 17975314 = 1 ∧ iter 178 161777825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17975314 ↔ P 161777825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 17975314 = iter 177 161777825 := by
  decide +kernel
/-- Cell 3 at j = 3900: u = 11 + 3900*16 = 62411, B = 35948818, arrivals 160/111. -/
theorem cell3_arrivals :
    iter 160 35948818 = 1 ∧ iter 111 323539361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35948818 ↔ P 323539361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35948818 ≠ iter k 323539361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3900: u = 19 + 3900*32 = 124819, B = 71895826, arrivals 150/80. -/
theorem cell4_arrivals :
    iter 150 71895826 = 1 ∧ iter 80 647062433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71895826 ↔ P 647062433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 71895826 = iter 149 647062433 := by
  decide +kernel
/-- Cell 5 at j = 3900: u = 3 + 3900*64 = 249603, B = 143771410, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 143771410 = 1 ∧ iter 181 1293942689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143771410 ↔ P 1293942689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 64, value 3509453. -/
theorem cell5_meet : iter 64 143771410 = iter 64 1293942689 := by
  decide +kernel
/-- Cell 6 at j = 3900: u = 99 + 3900*128 = 499299, B = 287596306, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 287596306 = 1 ∧ iter 163 2588366753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287596306 ↔ P 2588366753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 40995011. -/
theorem cell6_meet : iter 25 287596306 = iter 25 2588366753 := by
  decide +kernel
/-- Cell 7 at j = 3900: u = 35 + 3900*256 = 998435, B = 575098642, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 575098642 = 1 ∧ iter 88 5175887777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575098642 ↔ P 5175887777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57574802. -/
theorem cell7_meet : iter 16 575098642 = iter 16 5175887777 := by
  decide +kernel
/-- Cell 8 at j = 3900: u = 419 + 3900*512 = 1997219, B = 1150398226, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1150398226 = 1 ∧ iter 165 10353584033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150398226 ↔ P 10353584033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 12146807. -/
theorem cell8_meet : iter 24 1150398226 = iter 24 10353584033 := by
  decide +kernel
/-- Cell 9 at j = 3900: u = 675 + 3900*1024 = 3994275, B = 2300702482, arrivals 258/117. -/
theorem cell9_arrivals :
    iter 258 2300702482 = 1 ∧ iter 117 20706322337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2300702482 ↔ P 20706322337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2300702482 ≠ iter k 20706322337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3900: u = 163 + 3900*2048 = 7987363, B = 4600721170, arrivals 91/186. -/
theorem cell10_arrivals :
    iter 91 4600721170 = 1 ∧ iter 186 41406490529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4600721170 ↔ P 41406490529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4600721170 ≠ iter k 41406490529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3900: u = 1187 + 3900*4096 = 15975587, B = 9201938194, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 9201938194 = 1 ∧ iter 160 82817443745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9201938194 ↔ P 82817443745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 72870959. -/
theorem cell11_meet : iter 26 9201938194 = iter 26 82817443745 := by
  decide +kernel
/-- Cell 12 at j = 3900: u = 7331 + 3900*8192 = 31956131, B = 18406731538, arrivals 88/188. -/
theorem cell12_arrivals :
    iter 88 18406731538 = 1 ∧ iter 188 165660583841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18406731538 ↔ P 165660583841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 18406731538 = iter 187 165660583841 := by
  decide +kernel
/-- Cell 13 at j = 3900: u = 3235 + 3900*16384 = 63900835, B = 36806881042, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 36806881042 = 1 ∧ iter 189 331261929377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36806881042 ↔ P 331261929377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 262625447. -/
theorem cell13_meet : iter 42 36806881042 = iter 42 331261929377 := by
  decide +kernel
/-- Cell 14 at j = 3900: u = 11427 + 3900*32768 = 127806627, B = 73616617234, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 73616617234 = 1 ∧ iter 190 662549555105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73616617234 ↔ P 662549555105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 491886398. -/
theorem cell14_meet : iter 31 73616617234 = iter 31 662549555105 := by
  decide +kernel
/-- Cell 16 at j = 3900: u = 27811 + 3900*131072 = 511208611, B = 294456160018, arrivals 330/230. -/
theorem cell16_arrivals :
    iter 330 294456160018 = 1 ∧ iter 230 2650105440161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294456160018 ↔ P 2650105440161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 329, value 2. -/
theorem cell16_meet : iter 329 294456160018 = iter 329 2650105440161 := by
  decide +kernel
/-- Cell 17 at j = 3900: u = 224419 + 3900*262144 = 1022586019, B = 589009547026, arrivals 93/193. -/
theorem cell17_arrivals :
    iter 93 589009547026 = 1 ∧ iter 193 5301085923233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589009547026 ↔ P 5301085923233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 589009547026 = iter 192 5301085923233 := by
  decide +kernel
/-- Cell 18 at j = 3900: u = 93347 + 3900*524288 = 2044816547, B = 1177814331154, arrivals 294/389. -/
theorem cell18_arrivals :
    iter 294 1177814331154 = 1 ∧ iter 389 10600328980385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177814331154 ↔ P 10600328980385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1177814331154 ≠ iter k 10600328980385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3900: u = 409824419 + 3900*452984832 = 1767050669219, B = 1017821185470226, arrivals 299/272. -/
theorem cell28_arrivals :
    iter 299 1017821185470226 = 1 ∧ iter 272 9160390669232033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017821185470226 ↔ P 9160390669232033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1017821185470226 ≠ iter k 9160390669232033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3900: [0, 1, 3, 9, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4492882 ≠ iter k 40435937 ∧
    iter k 8986258 ≠ iter k 80876321 ∧
    iter k 35948818 ≠ iter k 323539361 ∧
    iter k 2300702482 ≠ iter k 20706322337 ∧
    iter k 4600721170 ≠ iter k 41406490529 ∧
    iter k 1177814331154 ≠ iter k 10600328980385 ∧
    iter k 1017821185470226 ≠ iter k 9160390669232033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3900
