set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2921.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2921, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2921 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2921.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2921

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










/-- Cell 0 at j = 2921: u = 0 + 2921*2 = 5842, B = 3365074, arrivals 74/163. -/
theorem cell0_arrivals :
    iter 74 3365074 = 1 ∧ iter 163 30285665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3365074 ↔ P 30285665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3365074 ≠ iter k 30285665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2921: u = 1 + 2921*4 = 11685, B = 6730642, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 6730642 = 1 ∧ iter 80 60575777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6730642 ↔ P 60575777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 37946. -/
theorem cell1_meet : iter 36 6730642 = iter 36 60575777 := by
  decide +kernel
/-- Cell 2 at j = 2921: u = 7 + 2921*8 = 23375, B = 13464082, arrivals 111/92. -/
theorem cell2_arrivals :
    iter 111 13464082 = 1 ∧ iter 92 121176737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13464082 ↔ P 121176737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13464082 ≠ iter k 121176737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2921: u = 11 + 2921*16 = 46747, B = 26926354, arrivals 204/93. -/
theorem cell3_arrivals :
    iter 204 26926354 = 1 ∧ iter 93 242337185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26926354 ↔ P 242337185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26926354 ≠ iter k 242337185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2921: u = 19 + 2921*32 = 93491, B = 53850898, arrivals 83/148. -/
theorem cell4_arrivals :
    iter 83 53850898 = 1 ∧ iter 148 484658081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53850898 ↔ P 484658081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53850898 ≠ iter k 484658081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2921: u = 3 + 2921*64 = 186947, B = 107681554, arrivals 103/206. -/
theorem cell5_arrivals :
    iter 103 107681554 = 1 ∧ iter 206 969133985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107681554 ↔ P 969133985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107681554 ≠ iter k 969133985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2921: u = 99 + 2921*128 = 373987, B = 215416594, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 215416594 = 1 ∧ iter 169 1938749345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215416594 ↔ P 1938749345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 122825018. -/
theorem cell6_meet : iter 23 215416594 = iter 23 1938749345 := by
  decide +kernel
/-- Cell 7 at j = 2921: u = 35 + 2921*256 = 747811, B = 430739218, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 430739218 = 1 ∧ iter 116 3876652961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430739218 ↔ P 3876652961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 64683839. -/
theorem cell7_meet : iter 17 430739218 = iter 17 3876652961 := by
  decide +kernel
/-- Cell 8 at j = 2921: u = 419 + 2921*512 = 1495971, B = 861679378, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 861679378 = 1 ∧ iter 82 7755114401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861679378 ↔ P 7755114401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 48524195. -/
theorem cell8_meet : iter 20 861679378 = iter 20 7755114401 := by
  decide +kernel
/-- Cell 9 at j = 2921: u = 675 + 2921*1024 = 2991779, B = 1723264786, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1723264786 = 1 ∧ iter 107 15509383073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1723264786 ↔ P 15509383073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 48521549. -/
theorem cell9_meet : iter 21 1723264786 = iter 21 15509383073 := by
  decide +kernel
/-- Cell 10 at j = 2921: u = 163 + 2921*2048 = 5982371, B = 3445845778, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 3445845778 = 1 ∧ iter 108 31012612001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3445845778 ↔ P 31012612001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 29, value 10232984. -/
theorem cell10_meet : iter 29 3445845778 = iter 29 31012612001 := by
  decide +kernel
/-- Cell 11 at j = 2921: u = 1187 + 2921*4096 = 11965603, B = 6892187410, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6892187410 = 1 ∧ iter 174 62029686689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6892187410 ↔ P 62029686689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 36882992. -/
theorem cell11_meet : iter 44 6892187410 = iter 44 62029686689 := by
  decide +kernel
/-- Cell 12 at j = 2921: u = 7331 + 2921*8192 = 23936163, B = 13787229970, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 13787229970 = 1 ∧ iter 194 124085069729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13787229970 ↔ P 124085069729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 1558082. -/
theorem cell12_meet : iter 67 13787229970 = iter 67 124085069729 := by
  decide +kernel
/-- Cell 13 at j = 2921: u = 3235 + 2921*16384 = 47860899, B = 27567877906, arrivals 214/176. -/
theorem cell13_arrivals :
    iter 214 27567877906 = 1 ∧ iter 176 248110901153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27567877906 ↔ P 248110901153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 27567877906 = iter 213 248110901153 := by
  decide +kernel
/-- Cell 14 at j = 2921: u = 11427 + 2921*32768 = 95726755, B = 55138610962, arrivals 169/158. -/
theorem cell14_arrivals :
    iter 169 55138610962 = 1 ∧ iter 158 496247498657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55138610962 ↔ P 496247498657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55138610962 ≠ iter k 496247498657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2921: u = 27811 + 2921*131072 = 382889123, B = 220544134930, arrivals 198/217. -/
theorem cell16_arrivals :
    iter 198 220544134930 = 1 ∧ iter 217 1984897214369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220544134930 ↔ P 1984897214369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 220544134930 ≠ iter k 1984897214369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2921: u = 224419 + 2921*262144 = 765947043, B = 441185496850, arrivals 126/126. -/
theorem cell17_arrivals :
    iter 126 441185496850 = 1 ∧ iter 126 3970669471649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441185496850 ↔ P 3970669471649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 1729226. -/
theorem cell17_meet : iter 56 441185496850 = iter 56 3970669471649 := by
  decide +kernel
/-- Cell 18 at j = 2921: u = 93347 + 2921*524288 = 1531538595, B = 882166230802, arrivals 181/192. -/
theorem cell18_arrivals :
    iter 181 882166230802 = 1 ∧ iter 192 7939496077217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882166230802 ↔ P 7939496077217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 882166230802 ≠ iter k 7939496077217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2921: u = 409824419 + 2921*452984832 = 1323578518691, B = 762381226766098, arrivals 197/224. -/
theorem cell28_arrivals :
    iter 197 762381226766098 = 1 ∧ iter 224 6861431040894881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762381226766098 ↔ P 6861431040894881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 762381226766098 ≠ iter k 6861431040894881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2921: [0, 2, 3, 4, 5, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3365074 ≠ iter k 30285665 ∧
    iter k 13464082 ≠ iter k 121176737 ∧
    iter k 26926354 ≠ iter k 242337185 ∧
    iter k 53850898 ≠ iter k 484658081 ∧
    iter k 107681554 ≠ iter k 969133985 ∧
    iter k 55138610962 ≠ iter k 496247498657 ∧
    iter k 220544134930 ≠ iter k 1984897214369 ∧
    iter k 882166230802 ≠ iter k 7939496077217 ∧
    iter k 762381226766098 ≠ iter k 6861431040894881 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2921
