set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 447.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 447, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 447 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 447.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ447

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










/-- Cell 0 at j = 447: u = 0 + 447*2 = 894, B = 515026, arrivals 108/135. -/
theorem cell0_arrivals :
    iter 108 515026 = 1 ∧ iter 135 4635233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515026 ↔ P 4635233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 515026 ≠ iter k 4635233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 447: u = 1 + 447*4 = 1789, B = 1030546, arrivals 63/139. -/
theorem cell1_arrivals :
    iter 63 1030546 = 1 ∧ iter 139 9274913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030546 ↔ P 9274913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 1030546 = iter 138 9274913 := by
  decide +kernel
/-- Cell 2 at j = 447: u = 7 + 447*8 = 3583, B = 2063890, arrivals 129/110. -/
theorem cell2_arrivals :
    iter 129 2063890 = 1 ∧ iter 110 18575009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2063890 ↔ P 18575009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2063890 ≠ iter k 18575009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 447: u = 11 + 447*16 = 7163, B = 4125970, arrivals 73/111. -/
theorem cell3_arrivals :
    iter 73 4125970 = 1 ∧ iter 111 37133729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4125970 ↔ P 37133729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 4125970 = iter 110 37133729 := by
  decide +kernel
/-- Cell 4 at j = 447: u = 19 + 447*32 = 14323, B = 8250130, arrivals 131/196. -/
theorem cell4_arrivals :
    iter 131 8250130 = 1 ∧ iter 196 74251169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8250130 ↔ P 74251169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8250130 ≠ iter k 74251169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 447: u = 3 + 447*64 = 28611, B = 16480018, arrivals 105/132. -/
theorem cell5_arrivals :
    iter 105 16480018 = 1 ∧ iter 132 148320161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16480018 ↔ P 148320161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16480018 ≠ iter k 148320161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 447: u = 99 + 447*128 = 57315, B = 33013522, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 33013522 = 1 ∧ iter 114 297121697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33013522 ↔ P 297121697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 99, value 38. -/
theorem cell6_meet : iter 99 33013522 = iter 99 297121697 := by
  decide +kernel
/-- Cell 7 at j = 447: u = 35 + 447*256 = 114467, B = 65933074, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 65933074 = 1 ∧ iter 99 593397665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65933074 ↔ P 593397665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 14851694. -/
theorem cell7_meet : iter 18 65933074 = iter 18 593397665 := by
  decide +kernel
/-- Cell 8 at j = 447: u = 419 + 447*512 = 229283, B = 132067090, arrivals 135/116. -/
theorem cell8_arrivals :
    iter 135 132067090 = 1 ∧ iter 116 1188603809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132067090 ↔ P 1188603809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 132067090 ≠ iter k 1188603809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 447: u = 675 + 447*1024 = 458403, B = 264040210, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 264040210 = 1 ∧ iter 144 2376361889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264040210 ↔ P 2376361889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 22079. -/
theorem cell9_meet : iter 50 264040210 = iter 50 2376361889 := by
  decide +kernel
/-- Cell 10 at j = 447: u = 163 + 447*2048 = 915619, B = 527396626, arrivals 148/118. -/
theorem cell10_arrivals :
    iter 148 527396626 = 1 ∧ iter 118 4746569633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527396626 ↔ P 4746569633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 527396626 = iter 147 4746569633 := by
  decide +kernel
/-- Cell 11 at j = 447: u = 1187 + 447*4096 = 1832099, B = 1055289106, arrivals 222/222. -/
theorem cell11_arrivals :
    iter 222 1055289106 = 1 ∧ iter 222 9497601953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055289106 ↔ P 9497601953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 20. -/
theorem cell11_meet : iter 216 1055289106 = iter 216 9497601953 := by
  decide +kernel
/-- Cell 12 at j = 447: u = 7331 + 447*8192 = 3669155, B = 2113433362, arrivals 101/147. -/
theorem cell12_arrivals :
    iter 101 2113433362 = 1 ∧ iter 147 19020900257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2113433362 ↔ P 19020900257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 2113433362 = iter 146 19020900257 := by
  decide +kernel
/-- Cell 13 at j = 447: u = 3235 + 447*16384 = 7326883, B = 4220284690, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 4220284690 = 1 ∧ iter 178 37982562209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4220284690 ↔ P 37982562209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 182. -/
theorem cell13_meet : iter 118 4220284690 = iter 118 37982562209 := by
  decide +kernel
/-- Cell 14 at j = 447: u = 11427 + 447*32768 = 14658723, B = 8443424530, arrivals 179/206. -/
theorem cell14_arrivals :
    iter 179 8443424530 = 1 ∧ iter 206 75990820769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8443424530 ↔ P 75990820769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8443424530 ≠ iter k 75990820769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 447: u = 27811 + 447*131072 = 58616995, B = 33763389202, arrivals 105/108. -/
theorem cell16_arrivals :
    iter 105 33763389202 = 1 ∧ iter 108 303870502817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33763389202 ↔ P 303870502817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 33763389202 ≠ iter k 303870502817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 447: u = 224419 + 447*262144 = 117402787, B = 67624005394, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 67624005394 = 1 ∧ iter 125 608616048545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67624005394 ↔ P 608616048545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 4467710. -/
theorem cell17_meet : iter 44 67624005394 = iter 44 608616048545 := by
  decide +kernel
/-- Cell 18 at j = 447: u = 93347 + 447*524288 = 234450083, B = 135043247890, arrivals 153/229. -/
theorem cell18_arrivals :
    iter 153 135043247890 = 1 ∧ iter 229 1215389231009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135043247890 ↔ P 1215389231009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 135043247890 = iter 228 1215389231009 := by
  decide +kernel
/-- Cell 28 at j = 447: u = 409824419 + 447*452984832 = 202894044323, B = 116866969530130, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 116866969530130 = 1 ∧ iter 177 1051802725771169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116866969530130 ↔ P 1051802725771169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 30884160755. -/
theorem cell28_meet : iter 42 116866969530130 = iter 42 1051802725771169 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 447: [0, 2, 4, 5, 8, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 515026 ≠ iter k 4635233 ∧
    iter k 2063890 ≠ iter k 18575009 ∧
    iter k 8250130 ≠ iter k 74251169 ∧
    iter k 16480018 ≠ iter k 148320161 ∧
    iter k 132067090 ≠ iter k 1188603809 ∧
    iter k 8443424530 ≠ iter k 75990820769 ∧
    iter k 33763389202 ≠ iter k 303870502817 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ447
