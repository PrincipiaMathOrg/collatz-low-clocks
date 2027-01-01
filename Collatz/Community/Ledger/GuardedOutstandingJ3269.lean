set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3269.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3269, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3269 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3269.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3269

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










/-- Cell 0 at j = 3269: u = 0 + 3269*2 = 6538, B = 3765970, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 3765970 = 1 ∧ iter 76 33893729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3765970 ↔ P 33893729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 42464. -/
theorem cell0_meet : iter 35 3765970 = iter 35 33893729 := by
  decide +kernel
/-- Cell 1 at j = 3269: u = 1 + 3269*4 = 13077, B = 7532434, arrivals 107/180. -/
theorem cell1_arrivals :
    iter 107 7532434 = 1 ∧ iter 180 67791905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7532434 ↔ P 67791905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7532434 ≠ iter k 67791905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3269: u = 7 + 3269*8 = 26159, B = 15067666, arrivals 162/127. -/
theorem cell2_arrivals :
    iter 162 15067666 = 1 ∧ iter 127 135608993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15067666 ↔ P 135608993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15067666 ≠ iter k 135608993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3269: u = 11 + 3269*16 = 52315, B = 30133522, arrivals 201/201. -/
theorem cell3_arrivals :
    iter 201 30133522 = 1 ∧ iter 201 271201697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30133522 ↔ P 271201697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 3818081. -/
theorem cell3_meet : iter 22 30133522 = iter 22 271201697 := by
  decide +kernel
/-- Cell 4 at j = 3269: u = 19 + 3269*32 = 104627, B = 60265234, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 60265234 = 1 ∧ iter 137 542387105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60265234 ↔ P 542387105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 143336. -/
theorem cell4_meet : iter 42 60265234 = iter 42 542387105 := by
  decide +kernel
/-- Cell 5 at j = 3269: u = 3 + 3269*64 = 209219, B = 120510226, arrivals 184/230. -/
theorem cell5_arrivals :
    iter 184 120510226 = 1 ∧ iter 230 1084592033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120510226 ↔ P 1084592033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 229, value 2. -/
theorem cell5_meet : iter 229 120510226 = iter 229 1084592033 := by
  decide +kernel
/-- Cell 6 at j = 3269: u = 99 + 3269*128 = 418531, B = 241073938, arrivals 131/120. -/
theorem cell6_arrivals :
    iter 131 241073938 = 1 ∧ iter 120 2169665441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241073938 ↔ P 2169665441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 241073938 ≠ iter k 2169665441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3269: u = 35 + 3269*256 = 836899, B = 482053906, arrivals 167/132. -/
theorem cell7_arrivals :
    iter 167 482053906 = 1 ∧ iter 132 4338485153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482053906 ↔ P 4338485153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 482053906 ≠ iter k 4338485153 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3269: u = 419 + 3269*512 = 1674147, B = 964308754, arrivals 206/195. -/
theorem cell8_arrivals :
    iter 206 964308754 = 1 ∧ iter 195 8678778785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964308754 ↔ P 8678778785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 964308754 ≠ iter k 8678778785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3269: u = 675 + 3269*1024 = 3348131, B = 1928523538, arrivals 123/134. -/
theorem cell9_arrivals :
    iter 123 1928523538 = 1 ∧ iter 134 17356711841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1928523538 ↔ P 17356711841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1928523538 ≠ iter k 17356711841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3269: u = 163 + 3269*2048 = 6695075, B = 3856363282, arrivals 143/170. -/
theorem cell10_arrivals :
    iter 143 3856363282 = 1 ∧ iter 170 34707269537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3856363282 ↔ P 34707269537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3856363282 ≠ iter k 34707269537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3269: u = 1187 + 3269*4096 = 13391011, B = 7713222418, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 7713222418 = 1 ∧ iter 136 69419001761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7713222418 ↔ P 69419001761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 61915043. -/
theorem cell11_meet : iter 45 7713222418 = iter 45 69419001761 := by
  decide +kernel
/-- Cell 12 at j = 3269: u = 7331 + 3269*8192 = 26786979, B = 15429299986, arrivals 191/202. -/
theorem cell12_arrivals :
    iter 191 15429299986 = 1 ∧ iter 202 138863699873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15429299986 ↔ P 138863699873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15429299986 ≠ iter k 138863699873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3269: u = 3235 + 3269*16384 = 53562531, B = 30852017938, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 30852017938 = 1 ∧ iter 119 277668161441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30852017938 ↔ P 277668161441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 96, value 1154. -/
theorem cell13_meet : iter 96 30852017938 = iter 96 277668161441 := by
  decide +kernel
/-- Cell 14 at j = 3269: u = 11427 + 3269*32768 = 107130019, B = 61706891026, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 61706891026 = 1 ∧ iter 174 555362019233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61706891026 ↔ P 555362019233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 161030936. -/
theorem cell14_meet : iter 91 61706891026 = iter 91 555362019233 := by
  decide +kernel
/-- Cell 16 at j = 3269: u = 27811 + 3269*131072 = 428502179, B = 246817255186, arrivals 122/195. -/
theorem cell16_arrivals :
    iter 122 246817255186 = 1 ∧ iter 195 2221355296673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246817255186 ↔ P 2221355296673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 246817255186 ≠ iter k 2221355296673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3269: u = 224419 + 3269*262144 = 857173155, B = 493731737362, arrivals 142/215. -/
theorem cell17_arrivals :
    iter 142 493731737362 = 1 ∧ iter 215 4443585636257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493731737362 ↔ P 4443585636257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 493731737362 ≠ iter k 4443585636257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3269: u = 93347 + 3269*524288 = 1713990819, B = 987258711826, arrivals 197/227. -/
theorem cell18_arrivals :
    iter 197 987258711826 = 1 ∧ iter 227 8885328406433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987258711826 ↔ P 8885328406433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 987258711826 = iter 226 8885328406433 := by
  decide +kernel
/-- Cell 28 at j = 3269: u = 409824419 + 3269*452984832 = 1481217240227, B = 853181130370834, arrivals 113/286. -/
theorem cell28_arrivals :
    iter 113 853181130370834 = 1 ∧ iter 286 7678630173337505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853181130370834 ↔ P 7678630173337505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 853181130370834 ≠ iter k 7678630173337505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3269: [1, 2, 6, 7, 8, 9, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7532434 ≠ iter k 67791905 ∧
    iter k 15067666 ≠ iter k 135608993 ∧
    iter k 241073938 ≠ iter k 2169665441 ∧
    iter k 482053906 ≠ iter k 4338485153 ∧
    iter k 964308754 ≠ iter k 8678778785 ∧
    iter k 1928523538 ≠ iter k 17356711841 ∧
    iter k 3856363282 ≠ iter k 34707269537 ∧
    iter k 15429299986 ≠ iter k 138863699873 ∧
    iter k 246817255186 ≠ iter k 2221355296673 ∧
    iter k 493731737362 ≠ iter k 4443585636257 ∧
    iter k 853181130370834 ≠ iter k 7678630173337505 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3269
