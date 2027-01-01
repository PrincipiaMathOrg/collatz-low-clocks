set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3970.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3970, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3970 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3970.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3970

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










/-- Cell 0 at j = 3970: u = 0 + 3970*2 = 7940, B = 4573522, arrivals 127/154. -/
theorem cell0_arrivals :
    iter 127 4573522 = 1 ∧ iter 154 41161697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4573522 ↔ P 41161697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4573522 ≠ iter k 41161697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3970: u = 1 + 3970*4 = 15881, B = 9147538, arrivals 58/58. -/
theorem cell1_arrivals :
    iter 58 9147538 = 1 ∧ iter 58 82327841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9147538 ↔ P 82327841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 162992. -/
theorem cell1_meet : iter 28 9147538 = iter 28 82327841 := by
  decide +kernel
/-- Cell 2 at j = 3970: u = 7 + 3970*8 = 31767, B = 18297874, arrivals 59/129. -/
theorem cell2_arrivals :
    iter 59 18297874 = 1 ∧ iter 129 164680865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18297874 ↔ P 164680865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 18297874 = iter 128 164680865 := by
  decide +kernel
/-- Cell 3 at j = 3970: u = 11 + 3970*16 = 63531, B = 36593938, arrivals 111/92. -/
theorem cell3_arrivals :
    iter 111 36593938 = 1 ∧ iter 92 329345441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36593938 ↔ P 329345441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36593938 ≠ iter k 329345441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3970: u = 19 + 3970*32 = 127059, B = 73186066, arrivals 61/177. -/
theorem cell4_arrivals :
    iter 61 73186066 = 1 ∧ iter 177 658674593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73186066 ↔ P 658674593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 73186066 = iter 176 658674593 := by
  decide +kernel
/-- Cell 5 at j = 3970: u = 3 + 3970*64 = 254083, B = 146351890, arrivals 151/162. -/
theorem cell5_arrivals :
    iter 151 146351890 = 1 ∧ iter 162 1317167009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146351890 ↔ P 1317167009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146351890 ≠ iter k 1317167009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3970: u = 99 + 3970*128 = 508259, B = 292757266, arrivals 163/152. -/
theorem cell6_arrivals :
    iter 163 292757266 = 1 ∧ iter 152 2634815393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292757266 ↔ P 2634815393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 292757266 ≠ iter k 2634815393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3970: u = 35 + 3970*256 = 1016355, B = 585420562, arrivals 64/153. -/
theorem cell7_arrivals :
    iter 64 585420562 = 1 ∧ iter 153 5268785057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585420562 ↔ P 5268785057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 585420562 ≠ iter k 5268785057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3970: u = 419 + 3970*512 = 2033059, B = 1171042066, arrivals 135/97. -/
theorem cell8_arrivals :
    iter 135 1171042066 = 1 ∧ iter 97 10539378593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171042066 ↔ P 10539378593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 1171042066 = iter 134 10539378593 := by
  decide +kernel
/-- Cell 9 at j = 3970: u = 675 + 3970*1024 = 4065955, B = 2341990162, arrivals 136/193. -/
theorem cell9_arrivals :
    iter 136 2341990162 = 1 ∧ iter 193 21077911457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2341990162 ↔ P 21077911457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2341990162 ≠ iter k 21077911457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3970: u = 163 + 3970*2048 = 8130723, B = 4683296530, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 4683296530 = 1 ∧ iter 164 42149668769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4683296530 ↔ P 42149668769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 27911. -/
theorem cell10_meet : iter 76 4683296530 = iter 76 42149668769 := by
  decide +kernel
/-- Cell 11 at j = 3970: u = 1187 + 3970*4096 = 16262307, B = 9367088914, arrivals 195/176. -/
theorem cell11_arrivals :
    iter 195 9367088914 = 1 ∧ iter 176 84303800225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9367088914 ↔ P 84303800225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9367088914 ≠ iter k 84303800225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3970: u = 7331 + 3970*8192 = 32529571, B = 18737032978, arrivals 69/139. -/
theorem cell12_arrivals :
    iter 69 18737032978 = 1 ∧ iter 139 168633296801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18737032978 ↔ P 168633296801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 18737032978 = iter 138 168633296801 := by
  decide +kernel
/-- Cell 13 at j = 3970: u = 3235 + 3970*16384 = 65047715, B = 37467483922, arrivals 186/235. -/
theorem cell13_arrivals :
    iter 186 37467483922 = 1 ∧ iter 235 337207355297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37467483922 ↔ P 337207355297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37467483922 ≠ iter k 337207355297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3970: u = 11427 + 3970*32768 = 130100387, B = 74937822994, arrivals 141/179. -/
theorem cell14_arrivals :
    iter 141 74937822994 = 1 ∧ iter 179 674440406945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74937822994 ↔ P 674440406945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 74937822994 = iter 178 674440406945 := by
  decide +kernel
/-- Cell 16 at j = 3970: u = 27811 + 3970*131072 = 520383651, B = 299740983058, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 299740983058 = 1 ∧ iter 173 2697668847521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299740983058 ↔ P 2697668847521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 445064105. -/
theorem cell16_meet : iter 30 299740983058 = iter 30 2697668847521 := by
  decide +kernel
/-- Cell 17 at j = 3970: u = 224419 + 3970*262144 = 1040936099, B = 599579193106, arrivals 144/228. -/
theorem cell17_arrivals :
    iter 144 599579193106 = 1 ∧ iter 228 5396212737953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599579193106 ↔ P 5396212737953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 599579193106 = iter 227 5396212737953 := by
  decide +kernel
/-- Cell 18 at j = 3970: u = 93347 + 3970*524288 = 2081516707, B = 1198953623314, arrivals 191/202. -/
theorem cell18_arrivals :
    iter 191 1198953623314 = 1 ∧ iter 202 10790582609825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198953623314 ↔ P 10790582609825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1198953623314 ≠ iter k 10790582609825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3970: u = 409824419 + 3970*452984832 = 1798759607459, B = 1036085533896466, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1036085533896466 = 1 ∧ iter 234 9324769805068193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036085533896466 ↔ P 9324769805068193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 231022041671. -/
theorem cell28_meet : iter 47 1036085533896466 = iter 47 9324769805068193 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3970: [0, 3, 5, 6, 7, 9, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4573522 ≠ iter k 41161697 ∧
    iter k 36593938 ≠ iter k 329345441 ∧
    iter k 146351890 ≠ iter k 1317167009 ∧
    iter k 292757266 ≠ iter k 2634815393 ∧
    iter k 585420562 ≠ iter k 5268785057 ∧
    iter k 2341990162 ≠ iter k 21077911457 ∧
    iter k 9367088914 ≠ iter k 84303800225 ∧
    iter k 37467483922 ≠ iter k 337207355297 ∧
    iter k 1198953623314 ≠ iter k 10790582609825 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3970
