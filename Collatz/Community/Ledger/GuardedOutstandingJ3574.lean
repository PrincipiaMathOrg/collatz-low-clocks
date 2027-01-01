set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3574.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3574, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3574 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3574.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3574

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










/-- Cell 0 at j = 3574: u = 0 + 3574*2 = 7148, B = 4117330, arrivals 149/233. -/
theorem cell0_arrivals :
    iter 149 4117330 = 1 ∧ iter 233 37055969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4117330 ↔ P 37055969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 232, value 2. -/
theorem cell0_meet : iter 232 4117330 = iter 232 37055969 := by
  decide +kernel
/-- Cell 1 at j = 3574: u = 1 + 3574*4 = 14297, B = 8235154, arrivals 131/112. -/
theorem cell1_arrivals :
    iter 131 8235154 = 1 ∧ iter 112 74116385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8235154 ↔ P 74116385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8235154 ≠ iter k 74116385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3574: u = 7 + 3574*8 = 28599, B = 16473106, arrivals 113/170. -/
theorem cell2_arrivals :
    iter 113 16473106 = 1 ∧ iter 170 148257953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16473106 ↔ P 148257953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16473106 ≠ iter k 148257953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3574: u = 11 + 3574*16 = 57195, B = 32944402, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 32944402 = 1 ∧ iter 152 296499617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32944402 ↔ P 296499617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 884. -/
theorem cell3_meet : iter 77 32944402 = iter 77 296499617 := by
  decide +kernel
/-- Cell 4 at j = 3574: u = 19 + 3574*32 = 114387, B = 65886994, arrivals 142/96. -/
theorem cell4_arrivals :
    iter 142 65886994 = 1 ∧ iter 96 592982945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65886994 ↔ P 592982945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 65886994 = iter 141 592982945 := by
  decide +kernel
/-- Cell 5 at j = 3574: u = 3 + 3574*64 = 228739, B = 131753746, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 131753746 = 1 ∧ iter 181 1185783713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131753746 ↔ P 1185783713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 2506916. -/
theorem cell5_meet : iter 39 131753746 = iter 39 1185783713 := by
  decide +kernel
/-- Cell 6 at j = 3574: u = 99 + 3574*128 = 457571, B = 263560978, arrivals 163/174. -/
theorem cell6_arrivals :
    iter 163 263560978 = 1 ∧ iter 174 2372048801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263560978 ↔ P 2372048801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 263560978 ≠ iter k 2372048801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3574: u = 35 + 3574*256 = 914979, B = 527027986, arrivals 240/137. -/
theorem cell7_arrivals :
    iter 240 527027986 = 1 ∧ iter 137 4743251873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527027986 ↔ P 4743251873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 527027986 ≠ iter k 4743251873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3574: u = 419 + 3574*512 = 1830307, B = 1054256914, arrivals 157/146. -/
theorem cell8_arrivals :
    iter 157 1054256914 = 1 ∧ iter 146 9488312225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054256914 ↔ P 9488312225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1054256914 ≠ iter k 9488312225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3574: u = 675 + 3574*1024 = 3660451, B = 2108419858, arrivals 101/242. -/
theorem cell9_arrivals :
    iter 101 2108419858 = 1 ∧ iter 242 18975778721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2108419858 ↔ P 18975778721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2108419858 ≠ iter k 18975778721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3574: u = 163 + 3574*2048 = 7319715, B = 4216155922, arrivals 159/224. -/
theorem cell10_arrivals :
    iter 159 4216155922 = 1 ∧ iter 224 37945403297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4216155922 ↔ P 37945403297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4216155922 ≠ iter k 37945403297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3574: u = 1187 + 3574*4096 = 14640291, B = 8432807698, arrivals 122/141. -/
theorem cell11_arrivals :
    iter 122 8432807698 = 1 ∧ iter 141 75895269281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8432807698 ↔ P 75895269281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8432807698 ≠ iter k 75895269281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3574: u = 7331 + 3574*8192 = 29285539, B = 16868470546, arrivals 161/169. -/
theorem cell12_arrivals :
    iter 161 16868470546 = 1 ∧ iter 169 151816234913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16868470546 ↔ P 151816234913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 16868470546 = iter 168 151816234913 := by
  decide +kernel
/-- Cell 13 at j = 3574: u = 3235 + 3574*16384 = 58559651, B = 33730359058, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 33730359058 = 1 ∧ iter 162 303573231521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33730359058 ↔ P 303573231521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 97, value 50942. -/
theorem cell13_meet : iter 97 33730359058 = iter 97 303573231521 := by
  decide +kernel
/-- Cell 14 at j = 3574: u = 11427 + 3574*32768 = 117124259, B = 67463573266, arrivals 163/125. -/
theorem cell14_arrivals :
    iter 163 67463573266 = 1 ∧ iter 125 607172159393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67463573266 ↔ P 607172159393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 67463573266 = iter 162 607172159393 := by
  decide +kernel
/-- Cell 16 at j = 3574: u = 27811 + 3574*131072 = 468479139, B = 269843984146, arrivals 127/241. -/
theorem cell16_arrivals :
    iter 127 269843984146 = 1 ∧ iter 241 2428595857313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269843984146 ↔ P 2428595857313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 269843984146 = iter 240 2428595857313 := by
  decide +kernel
/-- Cell 17 at j = 3574: u = 224419 + 3574*262144 = 937127075, B = 539785195282, arrivals 166/174. -/
theorem cell17_arrivals :
    iter 166 539785195282 = 1 ∧ iter 174 4858066757537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539785195282 ↔ P 4858066757537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 539785195282 = iter 173 4858066757537 := by
  decide +kernel
/-- Cell 18 at j = 3574: u = 93347 + 3574*524288 = 1873898659, B = 1079365627666, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1079365627666 = 1 ∧ iter 167 9714290648993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079365627666 ↔ P 9714290648993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 50942. -/
theorem cell18_meet : iter 102 1079365627666 = iter 102 9714290648993 := by
  decide +kernel
/-- Cell 28 at j = 3574: u = 409824419 + 3574*452984832 = 1619377613987, B = 932761505656594, arrivals 180/218. -/
theorem cell28_arrivals :
    iter 180 932761505656594 = 1 ∧ iter 218 8394853550909345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932761505656594 ↔ P 8394853550909345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 932761505656594 = iter 217 8394853550909345 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3574: [1, 2, 6, 7, 8, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8235154 ≠ iter k 74116385 ∧
    iter k 16473106 ≠ iter k 148257953 ∧
    iter k 263560978 ≠ iter k 2372048801 ∧
    iter k 527027986 ≠ iter k 4743251873 ∧
    iter k 1054256914 ≠ iter k 9488312225 ∧
    iter k 2108419858 ≠ iter k 18975778721 ∧
    iter k 4216155922 ≠ iter k 37945403297 ∧
    iter k 8432807698 ≠ iter k 75895269281 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3574
