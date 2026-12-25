set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2781.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2781, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2781 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2781.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2781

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










/-- Cell 0 at j = 2781: u = 0 + 2781*2 = 5562, B = 3203794, arrivals 66/66. -/
theorem cell0_arrivals :
    iter 66 3203794 = 1 ∧ iter 66 28834145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3203794 ↔ P 28834145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 1073. -/
theorem cell0_meet : iter 48 3203794 = iter 48 28834145 := by
  decide +kernel
/-- Cell 1 at j = 2781: u = 1 + 2781*4 = 11125, B = 6408082, arrivals 137/156. -/
theorem cell1_arrivals :
    iter 137 6408082 = 1 ∧ iter 156 57672737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6408082 ↔ P 57672737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6408082 ≠ iter k 57672737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2781: u = 7 + 2781*8 = 22255, B = 12818962, arrivals 84/130. -/
theorem cell2_arrivals :
    iter 84 12818962 = 1 ∧ iter 130 115370657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12818962 ↔ P 115370657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 12818962 = iter 129 115370657 := by
  decide +kernel
/-- Cell 3 at j = 2781: u = 11 + 2781*16 = 44507, B = 25636114, arrivals 85/158. -/
theorem cell3_arrivals :
    iter 85 25636114 = 1 ∧ iter 158 230725025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25636114 ↔ P 230725025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25636114 ≠ iter k 230725025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2781: u = 19 + 2781*32 = 89011, B = 51270418, arrivals 159/151. -/
theorem cell4_arrivals :
    iter 159 51270418 = 1 ∧ iter 151 461433761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51270418 ↔ P 461433761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 51270418 = iter 158 461433761 := by
  decide +kernel
/-- Cell 5 at j = 2781: u = 3 + 2781*64 = 177987, B = 102520594, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 102520594 = 1 ∧ iter 171 922685345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102520594 ↔ P 922685345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 2965952. -/
theorem cell5_meet : iter 59 102520594 = iter 59 922685345 := by
  decide +kernel
/-- Cell 6 at j = 2781: u = 99 + 2781*128 = 356067, B = 205094674, arrivals 172/172. -/
theorem cell6_arrivals :
    iter 172 205094674 = 1 ∧ iter 172 1845852065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205094674 ↔ P 1845852065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 47630. -/
theorem cell6_meet : iter 104 205094674 = iter 104 1845852065 := by
  decide +kernel
/-- Cell 7 at j = 2781: u = 35 + 2781*256 = 711971, B = 410095378, arrivals 162/189. -/
theorem cell7_arrivals :
    iter 162 410095378 = 1 ∧ iter 189 3690858401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410095378 ↔ P 3690858401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 410095378 ≠ iter k 3690858401 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2781: u = 419 + 2781*512 = 1424291, B = 820391698, arrivals 136/163. -/
theorem cell8_arrivals :
    iter 136 820391698 = 1 ∧ iter 163 7383525281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820391698 ↔ P 7383525281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 820391698 ≠ iter k 7383525281 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2781: u = 675 + 2781*1024 = 2848419, B = 1640689426, arrivals 137/110. -/
theorem cell9_arrivals :
    iter 137 1640689426 = 1 ∧ iter 110 14766204833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1640689426 ↔ P 14766204833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1640689426 ≠ iter k 14766204833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2781: u = 163 + 2781*2048 = 5695651, B = 3280695058, arrivals 165/165. -/
theorem cell10_arrivals :
    iter 165 3280695058 = 1 ∧ iter 165 29526255521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3280695058 ↔ P 29526255521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 47. -/
theorem cell10_meet : iter 99 3280695058 = iter 99 29526255521 := by
  decide +kernel
/-- Cell 11 at j = 2781: u = 1187 + 2781*4096 = 11392163, B = 6561885970, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6561885970 = 1 ∧ iter 112 59056973729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6561885970 ↔ P 59056973729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 443928134. -/
theorem cell11_meet : iter 34 6561885970 = iter 34 59056973729 := by
  decide +kernel
/-- Cell 12 at j = 2781: u = 7331 + 2781*8192 = 22789283, B = 13126627090, arrivals 140/224. -/
theorem cell12_arrivals :
    iter 140 13126627090 = 1 ∧ iter 224 118139643809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13126627090 ↔ P 118139643809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 13126627090 = iter 223 118139643809 := by
  decide +kernel
/-- Cell 13 at j = 2781: u = 3235 + 2781*16384 = 45567139, B = 26246672146, arrivals 179/168. -/
theorem cell13_arrivals :
    iter 179 26246672146 = 1 ∧ iter 168 236220049313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26246672146 ↔ P 236220049313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26246672146 ≠ iter k 236220049313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2781: u = 11427 + 2781*32768 = 91139235, B = 52496199442, arrivals 234/196. -/
theorem cell14_arrivals :
    iter 234 52496199442 = 1 ∧ iter 196 472465794977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52496199442 ↔ P 472465794977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 52496199442 = iter 233 472465794977 := by
  decide +kernel
/-- Cell 16 at j = 2781: u = 27811 + 2781*131072 = 364539043, B = 209974488850, arrivals 117/182. -/
theorem cell16_arrivals :
    iter 117 209974488850 = 1 ∧ iter 182 1889770399649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209974488850 ↔ P 1889770399649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 209974488850 ≠ iter k 1889770399649 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2781: u = 224419 + 2781*262144 = 729246883, B = 420046204690, arrivals 172/210. -/
theorem cell17_arrivals :
    iter 172 420046204690 = 1 ∧ iter 210 3780415842209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420046204690 ↔ P 3780415842209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 420046204690 = iter 209 3780415842209 := by
  decide +kernel
/-- Cell 18 at j = 2781: u = 93347 + 2781*524288 = 1458138275, B = 839887646482, arrivals 173/168. -/
theorem cell18_arrivals :
    iter 173 839887646482 = 1 ∧ iter 168 7558988818337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839887646482 ↔ P 7558988818337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 839887646482 ≠ iter k 7558988818337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2781: u = 409824419 + 2781*452984832 = 1260160642211, B = 725852529913618, arrivals 189/208. -/
theorem cell28_arrivals :
    iter 189 725852529913618 = 1 ∧ iter 208 6532672769222561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725852529913618 ↔ P 6532672769222561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 725852529913618 ≠ iter k 6532672769222561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2781: [1, 3, 7, 8, 9, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6408082 ≠ iter k 57672737 ∧
    iter k 25636114 ≠ iter k 230725025 ∧
    iter k 410095378 ≠ iter k 3690858401 ∧
    iter k 820391698 ≠ iter k 7383525281 ∧
    iter k 1640689426 ≠ iter k 14766204833 ∧
    iter k 26246672146 ≠ iter k 236220049313 ∧
    iter k 209974488850 ≠ iter k 1889770399649 ∧
    iter k 839887646482 ≠ iter k 7558988818337 ∧
    iter k 725852529913618 ≠ iter k 6532672769222561 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2781
