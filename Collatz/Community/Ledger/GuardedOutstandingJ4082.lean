set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4082.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4082, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4082 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4082.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4082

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










/-- Cell 0 at j = 4082: u = 0 + 4082*2 = 8164, B = 4702546, arrivals 73/119. -/
theorem cell0_arrivals :
    iter 73 4702546 = 1 ∧ iter 119 42322913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4702546 ↔ P 42322913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4702546 = iter 118 42322913 := by
  decide +kernel
/-- Cell 1 at j = 4082: u = 1 + 4082*4 = 16329, B = 9405586, arrivals 212/128. -/
theorem cell1_arrivals :
    iter 212 9405586 = 1 ∧ iter 128 84650273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9405586 ↔ P 84650273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 211, value 2. -/
theorem cell1_meet : iter 211 9405586 = iter 211 84650273 := by
  decide +kernel
/-- Cell 2 at j = 4082: u = 7 + 4082*8 = 32663, B = 18813970, arrivals 213/213. -/
theorem cell2_arrivals :
    iter 213 18813970 = 1 ∧ iter 213 169325729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18813970 ↔ P 169325729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 77, value 40871. -/
theorem cell2_meet : iter 77 18813970 = iter 77 169325729 := by
  decide +kernel
/-- Cell 3 at j = 4082: u = 11 + 4082*16 = 65323, B = 37626130, arrivals 119/92. -/
theorem cell3_arrivals :
    iter 119 37626130 = 1 ∧ iter 92 338635169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37626130 ↔ P 338635169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37626130 ≠ iter k 338635169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4082: u = 19 + 4082*32 = 130643, B = 75250450, arrivals 93/120. -/
theorem cell4_arrivals :
    iter 93 75250450 = 1 ∧ iter 120 677254049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75250450 ↔ P 677254049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75250450 ≠ iter k 677254049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4082: u = 3 + 4082*64 = 261251, B = 150480658, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 150480658 = 1 ∧ iter 124 1354325921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150480658 ↔ P 1354325921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 5726477. -/
theorem cell5_meet : iter 38 150480658 = iter 38 1354325921 := by
  decide +kernel
/-- Cell 6 at j = 4082: u = 99 + 4082*128 = 522595, B = 301014802, arrivals 179/109. -/
theorem cell6_arrivals :
    iter 179 301014802 = 1 ∧ iter 109 2709133217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301014802 ↔ P 2709133217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 301014802 = iter 178 2709133217 := by
  decide +kernel
/-- Cell 7 at j = 4082: u = 35 + 4082*256 = 1045027, B = 601935634, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 601935634 = 1 ∧ iter 126 5417420705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601935634 ↔ P 5417420705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 65, value 272099. -/
theorem cell7_meet : iter 65 601935634 = iter 65 5417420705 := by
  decide +kernel
/-- Cell 8 at j = 4082: u = 419 + 4082*512 = 2090403, B = 1204072210, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1204072210 = 1 ∧ iter 124 10836649889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204072210 ↔ P 10836649889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 203416616. -/
theorem cell8_meet : iter 20 1204072210 = iter 20 10836649889 := by
  decide +kernel
/-- Cell 9 at j = 4082: u = 675 + 4082*1024 = 4180643, B = 2408050450, arrivals 220/220. -/
theorem cell9_arrivals :
    iter 220 2408050450 = 1 ∧ iter 220 21672454049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2408050450 ↔ P 21672454049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 57208691. -/
theorem cell9_meet : iter 26 2408050450 = iter 26 21672454049 := by
  decide +kernel
/-- Cell 10 at j = 4082: u = 163 + 4082*2048 = 8360099, B = 4815417106, arrivals 129/248. -/
theorem cell10_arrivals :
    iter 129 4815417106 = 1 ∧ iter 248 43338753953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4815417106 ↔ P 43338753953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4815417106 ≠ iter k 43338753953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4082: u = 1187 + 4082*4096 = 16721059, B = 9631330066, arrivals 260/203. -/
theorem cell11_arrivals :
    iter 260 9631330066 = 1 ∧ iter 203 86681970593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9631330066 ↔ P 86681970593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9631330066 ≠ iter k 86681970593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4082: u = 7331 + 4082*8192 = 33447075, B = 19265515282, arrivals 223/131. -/
theorem cell12_arrivals :
    iter 223 19265515282 = 1 ∧ iter 131 173389637537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19265515282 ↔ P 173389637537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19265515282 = iter 222 173389637537 := by
  decide +kernel
/-- Cell 13 at j = 4082: u = 3235 + 4082*16384 = 66882723, B = 38524448530, arrivals 186/251. -/
theorem cell13_arrivals :
    iter 186 38524448530 = 1 ∧ iter 251 346720036769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38524448530 ↔ P 346720036769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38524448530 ≠ iter k 346720036769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4082: u = 11427 + 4082*32768 = 133770403, B = 77051752210, arrivals 225/206. -/
theorem cell14_arrivals :
    iter 225 77051752210 = 1 ∧ iter 206 693465769889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77051752210 ↔ P 693465769889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77051752210 ≠ iter k 693465769889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4082: u = 27811 + 4082*131072 = 535063715, B = 308196699922, arrivals 162/189. -/
theorem cell16_arrivals :
    iter 162 308196699922 = 1 ∧ iter 189 2773770299297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308196699922 ↔ P 2773770299297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308196699922 ≠ iter k 2773770299297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4082: u = 224419 + 4082*262144 = 1070296227, B = 616490626834, arrivals 190/120. -/
theorem cell17_arrivals :
    iter 190 616490626834 = 1 ∧ iter 120 5548415641505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616490626834 ↔ P 5548415641505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 616490626834 = iter 189 5548415641505 := by
  decide +kernel
/-- Cell 18 at j = 4082: u = 93347 + 4082*524288 = 2140236963, B = 1232776490770, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1232776490770 = 1 ∧ iter 153 11094988416929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232776490770 ↔ P 11094988416929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 297540524. -/
theorem cell18_meet : iter 77 1232776490770 = iter 77 11094988416929 := by
  decide +kernel
/-- Cell 28 at j = 4082: u = 409824419 + 4082*452984832 = 1849493908643, B = 1065308491378450, arrivals 196/215. -/
theorem cell28_arrivals :
    iter 196 1065308491378450 = 1 ∧ iter 215 9587776422406049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065308491378450 ↔ P 9587776422406049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1065308491378450 ≠ iter k 9587776422406049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4082: [3, 4, 10, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37626130 ≠ iter k 338635169 ∧
    iter k 75250450 ≠ iter k 677254049 ∧
    iter k 4815417106 ≠ iter k 43338753953 ∧
    iter k 9631330066 ≠ iter k 86681970593 ∧
    iter k 38524448530 ≠ iter k 346720036769 ∧
    iter k 77051752210 ≠ iter k 693465769889 ∧
    iter k 308196699922 ≠ iter k 2773770299297 ∧
    iter k 1065308491378450 ≠ iter k 9587776422406049 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4082
