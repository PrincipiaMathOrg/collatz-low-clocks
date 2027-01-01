set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1228.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1228, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1228 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1228.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1228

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










/-- Cell 0 at j = 1228: u = 0 + 1228*2 = 2456, B = 1414738, arrivals 73/157. -/
theorem cell0_arrivals :
    iter 73 1414738 = 1 ∧ iter 157 12732641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1414738 ↔ P 12732641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 1414738 = iter 156 12732641 := by
  decide +kernel
/-- Cell 1 at j = 1228: u = 1 + 1228*4 = 4913, B = 2829970, arrivals 74/150. -/
theorem cell1_arrivals :
    iter 74 2829970 = 1 ∧ iter 150 25469729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2829970 ↔ P 25469729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 2829970 = iter 149 25469729 := by
  decide +kernel
/-- Cell 2 at j = 1228: u = 7 + 1228*8 = 9831, B = 5662738, arrivals 94/216. -/
theorem cell2_arrivals :
    iter 94 5662738 = 1 ∧ iter 216 50964641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5662738 ↔ P 50964641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 215, value 2. -/
theorem cell2_meet : iter 215 5662738 = iter 215 50964641 := by
  decide +kernel
/-- Cell 3 at j = 1228: u = 11 + 1228*16 = 19659, B = 11323666, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 11323666 = 1 ∧ iter 79 101912993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11323666 ↔ P 101912993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 453971. -/
theorem cell3_meet : iter 30 11323666 = iter 30 101912993 := by
  decide +kernel
/-- Cell 4 at j = 1228: u = 19 + 1228*32 = 39315, B = 22645522, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 22645522 = 1 ∧ iter 77 203809697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22645522 ↔ P 203809697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 637625. -/
theorem cell4_meet : iter 21 22645522 = iter 21 203809697 := by
  decide +kernel
/-- Cell 5 at j = 1228: u = 3 + 1228*64 = 78595, B = 45270802, arrivals 135/162. -/
theorem cell5_arrivals :
    iter 135 45270802 = 1 ∧ iter 162 407437217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45270802 ↔ P 407437217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45270802 ≠ iter k 407437217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1228: u = 99 + 1228*128 = 157283, B = 90595090, arrivals 106/98. -/
theorem cell6_arrivals :
    iter 106 90595090 = 1 ∧ iter 98 815355809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90595090 ↔ P 815355809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 90595090 = iter 105 815355809 := by
  decide +kernel
/-- Cell 7 at j = 1228: u = 35 + 1228*256 = 314403, B = 181096210, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 181096210 = 1 ∧ iter 145 1629865889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181096210 ↔ P 1629865889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18130070. -/
theorem cell7_meet : iter 16 181096210 = iter 16 1629865889 := by
  decide +kernel
/-- Cell 8 at j = 1228: u = 419 + 1228*512 = 629155, B = 362393362, arrivals 184/108. -/
theorem cell8_arrivals :
    iter 184 362393362 = 1 ∧ iter 108 3261540257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362393362 ↔ P 3261540257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 362393362 = iter 183 3261540257 := by
  decide +kernel
/-- Cell 9 at j = 1228: u = 675 + 1228*1024 = 1258147, B = 724692754, arrivals 85/196. -/
theorem cell9_arrivals :
    iter 85 724692754 = 1 ∧ iter 196 6522234785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724692754 ↔ P 6522234785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 724692754 ≠ iter k 6522234785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1228: u = 163 + 1228*2048 = 2515107, B = 1448701714, arrivals 140/121. -/
theorem cell10_arrivals :
    iter 140 1448701714 = 1 ∧ iter 121 13038315425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1448701714 ↔ P 13038315425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1448701714 ≠ iter k 13038315425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1228: u = 1187 + 1228*4096 = 5031075, B = 2897899282, arrivals 84/149. -/
theorem cell11_arrivals :
    iter 84 2897899282 = 1 ∧ iter 149 26081093537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2897899282 ↔ P 26081093537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2897899282 ≠ iter k 26081093537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1228: u = 7331 + 1228*8192 = 10067107, B = 5798653714, arrivals 226/123. -/
theorem cell12_arrivals :
    iter 226 5798653714 = 1 ∧ iter 123 52187883425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5798653714 ↔ P 52187883425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5798653714 ≠ iter k 52187883425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1228: u = 3235 + 1228*16384 = 20122787, B = 11590725394, arrivals 235/135. -/
theorem cell13_arrivals :
    iter 235 11590725394 = 1 ∧ iter 135 104316528545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11590725394 ↔ P 104316528545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 11590725394 = iter 234 104316528545 := by
  decide +kernel
/-- Cell 14 at j = 1228: u = 11427 + 1228*32768 = 40250531, B = 23184305938, arrivals 198/190. -/
theorem cell14_arrivals :
    iter 198 23184305938 = 1 ∧ iter 190 208658753441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23184305938 ↔ P 208658753441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 23184305938 = iter 197 208658753441 := by
  decide +kernel
/-- Cell 16 at j = 1228: u = 27811 + 1228*131072 = 160984227, B = 92726914834, arrivals 138/154. -/
theorem cell16_arrivals :
    iter 138 92726914834 = 1 ∧ iter 154 834542233505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92726914834 ↔ P 834542233505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 92726914834 = iter 153 834542233505 := by
  decide +kernel
/-- Cell 17 at j = 1228: u = 224419 + 1228*262144 = 322137251, B = 185551056658, arrivals 193/304. -/
theorem cell17_arrivals :
    iter 193 185551056658 = 1 ∧ iter 304 1669959509921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185551056658 ↔ P 1669959509921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 185551056658 ≠ iter k 1669959509921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1228: u = 93347 + 1228*524288 = 643919011, B = 370897350418, arrivals 129/286. -/
theorem cell18_arrivals :
    iter 129 370897350418 = 1 ∧ iter 286 3338076153761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370897350418 ↔ P 3338076153761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 370897350418 ≠ iter k 3338076153761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1228: u = 409824419 + 1228*452984832 = 556675198115, B = 320644914114322, arrivals 210/264. -/
theorem cell28_arrivals :
    iter 210 320644914114322 = 1 ∧ iter 264 2885804227028897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320644914114322 ↔ P 2885804227028897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 320644914114322 = iter 263 2885804227028897 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1228: [5, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 45270802 ≠ iter k 407437217 ∧
    iter k 724692754 ≠ iter k 6522234785 ∧
    iter k 1448701714 ≠ iter k 13038315425 ∧
    iter k 2897899282 ≠ iter k 26081093537 ∧
    iter k 5798653714 ≠ iter k 52187883425 ∧
    iter k 185551056658 ≠ iter k 1669959509921 ∧
    iter k 370897350418 ≠ iter k 3338076153761 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1228
