set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1270.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1270, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1270 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1270.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1270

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










/-- Cell 0 at j = 1270: u = 0 + 1270*2 = 2540, B = 1463122, arrivals 100/146. -/
theorem cell0_arrivals :
    iter 100 1463122 = 1 ∧ iter 146 13168097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1463122 ↔ P 13168097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1463122 = iter 145 13168097 := by
  decide +kernel
/-- Cell 1 at j = 1270: u = 1 + 1270*4 = 5081, B = 2926738, arrivals 120/82. -/
theorem cell1_arrivals :
    iter 120 2926738 = 1 ∧ iter 82 26340641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2926738 ↔ P 26340641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 2926738 = iter 119 26340641 := by
  decide +kernel
/-- Cell 2 at j = 1270: u = 7 + 1270*8 = 10167, B = 5856274, arrivals 121/140. -/
theorem cell2_arrivals :
    iter 121 5856274 = 1 ∧ iter 140 52706465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5856274 ↔ P 52706465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5856274 ≠ iter k 52706465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1270: u = 11 + 1270*16 = 20331, B = 11710738, arrivals 65/225. -/
theorem cell3_arrivals :
    iter 65 11710738 = 1 ∧ iter 225 105396641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11710738 ↔ P 105396641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 11710738 = iter 224 105396641 := by
  decide +kernel
/-- Cell 4 at j = 1270: u = 19 + 1270*32 = 40659, B = 23419666, arrivals 88/215. -/
theorem cell4_arrivals :
    iter 88 23419666 = 1 ∧ iter 215 210776993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23419666 ↔ P 210776993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23419666 ≠ iter k 210776993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1270: u = 3 + 1270*64 = 81283, B = 46819090, arrivals 124/135. -/
theorem cell5_arrivals :
    iter 124 46819090 = 1 ∧ iter 135 421371809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46819090 ↔ P 421371809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46819090 ≠ iter k 421371809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1270: u = 99 + 1270*128 = 162659, B = 93691666, arrivals 190/90. -/
theorem cell6_arrivals :
    iter 190 93691666 = 1 ∧ iter 90 843224993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93691666 ↔ P 843224993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 93691666 = iter 189 843224993 := by
  decide +kernel
/-- Cell 7 at j = 1270: u = 35 + 1270*256 = 325155, B = 187289362, arrivals 107/137. -/
theorem cell7_arrivals :
    iter 107 187289362 = 1 ∧ iter 137 1685604257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187289362 ↔ P 1685604257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 187289362 = iter 136 1685604257 := by
  decide +kernel
/-- Cell 8 at j = 1270: u = 419 + 1270*512 = 650659, B = 374779666, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 374779666 = 1 ∧ iter 73 3373016993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374779666 ↔ P 3373016993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 2817200. -/
theorem cell8_meet : iter 34 374779666 = iter 34 3373016993 := by
  decide +kernel
/-- Cell 9 at j = 1270: u = 675 + 1270*1024 = 1301155, B = 749465362, arrivals 123/193. -/
theorem cell9_arrivals :
    iter 123 749465362 = 1 ∧ iter 193 6745188257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749465362 ↔ P 6745188257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 749465362 = iter 192 6745188257 := by
  decide +kernel
/-- Cell 10 at j = 1270: u = 163 + 1270*2048 = 2601123, B = 1498246930, arrivals 129/232. -/
theorem cell10_arrivals :
    iter 129 1498246930 = 1 ∧ iter 232 13484222369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1498246930 ↔ P 13484222369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1498246930 ≠ iter k 13484222369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1270: u = 1187 + 1270*4096 = 5203107, B = 2996989714, arrivals 122/214. -/
theorem cell11_arrivals :
    iter 122 2996989714 = 1 ∧ iter 214 26972907425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2996989714 ↔ P 26972907425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 2996989714 = iter 213 26972907425 := by
  decide +kernel
/-- Cell 12 at j = 1270: u = 7331 + 1270*8192 = 10411171, B = 5996834578, arrivals 215/126. -/
theorem cell12_arrivals :
    iter 215 5996834578 = 1 ∧ iter 126 53971511201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5996834578 ↔ P 53971511201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5996834578 ≠ iter k 53971511201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1270: u = 3235 + 1270*16384 = 20810915, B = 11987087122, arrivals 143/159. -/
theorem cell13_arrivals :
    iter 143 11987087122 = 1 ∧ iter 159 107883784097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11987087122 ↔ P 107883784097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 11987087122 = iter 158 107883784097 := by
  decide +kernel
/-- Cell 14 at j = 1270: u = 11427 + 1270*32768 = 41626787, B = 23977029394, arrivals 128/190. -/
theorem cell14_arrivals :
    iter 128 23977029394 = 1 ∧ iter 190 215793264545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23977029394 ↔ P 215793264545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 23977029394 = iter 189 215793264545 := by
  decide +kernel
/-- Cell 16 at j = 1270: u = 27811 + 1270*131072 = 166489251, B = 95897808658, arrivals 127/130. -/
theorem cell16_arrivals :
    iter 127 95897808658 = 1 ∧ iter 130 863080277921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95897808658 ↔ P 863080277921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 95897808658 ≠ iter k 863080277921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1270: u = 224419 + 1270*262144 = 333147299, B = 191892844306, arrivals 147/163. -/
theorem cell17_arrivals :
    iter 147 191892844306 = 1 ∧ iter 163 1727035598753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191892844306 ↔ P 1727035598753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 191892844306 = iter 162 1727035598753 := by
  decide +kernel
/-- Cell 18 at j = 1270: u = 93347 + 1270*524288 = 665939107, B = 383580925714, arrivals 129/221. -/
theorem cell18_arrivals :
    iter 129 383580925714 = 1 ∧ iter 221 3452228331425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383580925714 ↔ P 3452228331425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 383580925714 = iter 220 3452228331425 := by
  decide +kernel
/-- Cell 28 at j = 1270: u = 409824419 + 1270*452984832 = 575700561059, B = 331603523170066, arrivals 310/191. -/
theorem cell28_arrivals :
    iter 310 331603523170066 = 1 ∧ iter 191 2984431708530593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331603523170066 ↔ P 2984431708530593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 331603523170066 ≠ iter k 2984431708530593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1270: [2, 4, 5, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5856274 ≠ iter k 52706465 ∧
    iter k 23419666 ≠ iter k 210776993 ∧
    iter k 46819090 ≠ iter k 421371809 ∧
    iter k 1498246930 ≠ iter k 13484222369 ∧
    iter k 5996834578 ≠ iter k 53971511201 ∧
    iter k 95897808658 ≠ iter k 863080277921 ∧
    iter k 331603523170066 ≠ iter k 2984431708530593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1270
