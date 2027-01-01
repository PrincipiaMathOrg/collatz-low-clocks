set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2784.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2784, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2784 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2784.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2784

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










/-- Cell 0 at j = 2784: u = 0 + 2784*2 = 5568, B = 3207250, arrivals 193/193. -/
theorem cell0_arrivals :
    iter 193 3207250 = 1 ∧ iter 193 28865249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3207250 ↔ P 28865249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 34796. -/
theorem cell0_meet : iter 62 3207250 = iter 62 28865249 := by
  decide +kernel
/-- Cell 1 at j = 2784: u = 1 + 2784*4 = 11137, B = 6414994, arrivals 83/137. -/
theorem cell1_arrivals :
    iter 83 6414994 = 1 ∧ iter 137 57734945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6414994 ↔ P 57734945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6414994 = iter 136 57734945 := by
  decide +kernel
/-- Cell 2 at j = 2784: u = 7 + 2784*8 = 22279, B = 12832786, arrivals 157/176. -/
theorem cell2_arrivals :
    iter 157 12832786 = 1 ∧ iter 176 115495073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12832786 ↔ P 115495073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12832786 ≠ iter k 115495073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2784: u = 11 + 2784*16 = 44555, B = 25663762, arrivals 104/158. -/
theorem cell3_arrivals :
    iter 104 25663762 = 1 ∧ iter 158 230973857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25663762 ↔ P 230973857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25663762 = iter 157 230973857 := by
  decide +kernel
/-- Cell 4 at j = 2784: u = 19 + 2784*32 = 89107, B = 51325714, arrivals 159/159. -/
theorem cell4_arrivals :
    iter 159 51325714 = 1 ∧ iter 159 461931425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51325714 ↔ P 461931425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 47. -/
theorem cell4_meet : iter 93 51325714 = iter 93 461931425 := by
  decide +kernel
/-- Cell 5 at j = 2784: u = 3 + 2784*64 = 178179, B = 102631186, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 102631186 = 1 ∧ iter 103 923680673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102631186 ↔ P 923680673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 514316. -/
theorem cell5_meet : iter 33 102631186 = iter 33 923680673 := by
  decide +kernel
/-- Cell 6 at j = 2784: u = 99 + 2784*128 = 356451, B = 205315858, arrivals 96/226. -/
theorem cell6_arrivals :
    iter 96 205315858 = 1 ∧ iter 226 1847842721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205315858 ↔ P 1847842721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 205315858 = iter 225 1847842721 := by
  decide +kernel
/-- Cell 7 at j = 2784: u = 35 + 2784*256 = 712739, B = 410537746, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 410537746 = 1 ∧ iter 162 3694839713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410537746 ↔ P 3694839713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41100131. -/
theorem cell7_meet : iter 16 410537746 = iter 16 3694839713 := by
  decide +kernel
/-- Cell 8 at j = 2784: u = 419 + 2784*512 = 1425827, B = 821276434, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 821276434 = 1 ∧ iter 174 7391487905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821276434 ↔ P 7391487905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 61665284. -/
theorem cell8_meet : iter 18 821276434 = iter 18 7391487905 := by
  decide +kernel
/-- Cell 9 at j = 2784: u = 675 + 2784*1024 = 2851491, B = 1642458898, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1642458898 = 1 ∧ iter 107 14782130081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1642458898 ↔ P 14782130081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 21728. -/
theorem cell9_meet : iter 59 1642458898 = iter 59 14782130081 := by
  decide +kernel
/-- Cell 10 at j = 2784: u = 163 + 2784*2048 = 5701795, B = 3284234002, arrivals 165/157. -/
theorem cell10_arrivals :
    iter 165 3284234002 = 1 ∧ iter 157 29558106017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3284234002 ↔ P 29558106017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3284234002 = iter 164 29558106017 := by
  decide +kernel
/-- Cell 11 at j = 2784: u = 1187 + 2784*4096 = 11404451, B = 6568963858, arrivals 128/204. -/
theorem cell11_arrivals :
    iter 128 6568963858 = 1 ∧ iter 204 59120674721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6568963858 ↔ P 59120674721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6568963858 = iter 203 59120674721 := by
  decide +kernel
/-- Cell 12 at j = 2784: u = 7331 + 2784*8192 = 22813859, B = 13140782866, arrivals 186/148. -/
theorem cell12_arrivals :
    iter 186 13140782866 = 1 ∧ iter 148 118267045793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13140782866 ↔ P 118267045793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 13140782866 = iter 185 118267045793 := by
  decide +kernel
/-- Cell 13 at j = 2784: u = 3235 + 2784*16384 = 45616291, B = 26274983698, arrivals 168/176. -/
theorem cell13_arrivals :
    iter 168 26274983698 = 1 ∧ iter 176 236474853281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26274983698 ↔ P 236474853281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 26274983698 = iter 175 236474853281 := by
  decide +kernel
/-- Cell 14 at j = 2784: u = 11427 + 2784*32768 = 91237539, B = 52552822546, arrivals 207/207. -/
theorem cell14_arrivals :
    iter 207 52552822546 = 1 ∧ iter 207 472975402913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52552822546 ↔ P 472975402913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 23436020. -/
theorem cell14_meet : iter 46 52552822546 = iter 46 472975402913 := by
  decide +kernel
/-- Cell 16 at j = 2784: u = 27811 + 2784*131072 = 364932259, B = 210200981266, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 210200981266 = 1 ∧ iter 133 1891808831393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210200981266 ↔ P 1891808831393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 395017400. -/
theorem cell16_meet : iter 36 210200981266 = iter 36 1891808831393 := by
  decide +kernel
/-- Cell 17 at j = 2784: u = 224419 + 2784*262144 = 730033315, B = 420499189522, arrivals 199/118. -/
theorem cell17_arrivals :
    iter 199 420499189522 = 1 ∧ iter 118 3784492705697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420499189522 ↔ P 3784492705697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 420499189522 ≠ iter k 3784492705697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2784: u = 93347 + 2784*524288 = 1459711139, B = 840793616146, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 840793616146 = 1 ∧ iter 173 7567142545313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840793616146 ↔ P 7567142545313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 371162. -/
theorem cell18_meet : iter 75 840793616146 = iter 75 7567142545313 := by
  decide +kernel
/-- Cell 28 at j = 2784: u = 409824419 + 2784*452984832 = 1261519596707, B = 726635287703314, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 726635287703314 = 1 ∧ iter 235 6539717589329825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726635287703314 ↔ P 6539717589329825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 144019656227. -/
theorem cell28_meet : iter 44 726635287703314 = iter 44 6539717589329825 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2784: [2, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12832786 ≠ iter k 115495073 ∧
    iter k 420499189522 ≠ iter k 3784492705697 :=
  ⟨cell2_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2784
