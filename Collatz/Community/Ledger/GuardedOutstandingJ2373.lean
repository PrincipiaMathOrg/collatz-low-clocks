set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2373.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2373, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2373 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2373.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2373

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










/-- Cell 0 at j = 2373: u = 0 + 2373*2 = 4746, B = 2733778, arrivals 58/74. -/
theorem cell0_arrivals :
    iter 58 2733778 = 1 ∧ iter 74 24604001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2733778 ↔ P 24604001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 2. -/
theorem cell0_meet : iter 73 2733778 = iter 73 24604001 := by
  decide +kernel
/-- Cell 1 at j = 2373: u = 1 + 2373*4 = 9493, B = 5468050, arrivals 86/127. -/
theorem cell1_arrivals :
    iter 86 5468050 = 1 ∧ iter 127 49212449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5468050 ↔ P 49212449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5468050 ≠ iter k 49212449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2373: u = 7 + 2373*8 = 18991, B = 10938898, arrivals 76/125. -/
theorem cell2_arrivals :
    iter 76 10938898 = 1 ∧ iter 125 98450081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10938898 ↔ P 98450081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10938898 ≠ iter k 98450081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2373: u = 11 + 2373*16 = 37979, B = 21875986, arrivals 88/153. -/
theorem cell3_arrivals :
    iter 88 21875986 = 1 ∧ iter 153 196883873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21875986 ↔ P 196883873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21875986 ≠ iter k 196883873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2373: u = 19 + 2373*32 = 75955, B = 43750162, arrivals 154/219. -/
theorem cell4_arrivals :
    iter 154 43750162 = 1 ∧ iter 219 393751457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43750162 ↔ P 393751457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43750162 ≠ iter k 393751457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2373: u = 3 + 2373*64 = 151875, B = 87480082, arrivals 174/174. -/
theorem cell5_arrivals :
    iter 174 87480082 = 1 ∧ iter 174 787320737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87480082 ↔ P 787320737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 19974089. -/
theorem cell5_meet : iter 37 87480082 = iter 37 787320737 := by
  decide +kernel
/-- Cell 6 at j = 2373: u = 99 + 2373*128 = 303843, B = 175013650, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 175013650 = 1 ∧ iter 148 1575122849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175013650 ↔ P 1575122849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 1873145. -/
theorem cell6_meet : iter 43 175013650 = iter 43 1575122849 := by
  decide +kernel
/-- Cell 7 at j = 2373: u = 35 + 2373*256 = 607523, B = 349933330, arrivals 222/130. -/
theorem cell7_arrivals :
    iter 222 349933330 = 1 ∧ iter 130 3149399969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349933330 ↔ P 3149399969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 221, value 2. -/
theorem cell7_meet : iter 221 349933330 = iter 221 3149399969 := by
  decide +kernel
/-- Cell 8 at j = 2373: u = 419 + 2373*512 = 1215395, B = 700067602, arrivals 139/150. -/
theorem cell8_arrivals :
    iter 139 700067602 = 1 ∧ iter 150 6300608417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700067602 ↔ P 6300608417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 700067602 ≠ iter k 6300608417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2373: u = 675 + 2373*1024 = 2430627, B = 1400041234, arrivals 94/151. -/
theorem cell9_arrivals :
    iter 94 1400041234 = 1 ∧ iter 151 12600371105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1400041234 ↔ P 12600371105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1400041234 ≠ iter k 12600371105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2373: u = 163 + 2373*2048 = 4860067, B = 2799398674, arrivals 160/136. -/
theorem cell10_arrivals :
    iter 160 2799398674 = 1 ∧ iter 136 25194588065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2799398674 ↔ P 25194588065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2799398674 = iter 159 25194588065 := by
  decide +kernel
/-- Cell 11 at j = 2373: u = 1187 + 2373*4096 = 9720995, B = 5599293202, arrivals 226/226. -/
theorem cell11_arrivals :
    iter 226 5599293202 = 1 ∧ iter 226 50393638817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5599293202 ↔ P 50393638817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 125, value 4070. -/
theorem cell11_meet : iter 125 5599293202 = iter 125 50393638817 := by
  decide +kernel
/-- Cell 12 at j = 2373: u = 7331 + 2373*8192 = 19446947, B = 11201441554, arrivals 154/143. -/
theorem cell12_arrivals :
    iter 154 11201441554 = 1 ∧ iter 143 100812973985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11201441554 ↔ P 100812973985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11201441554 ≠ iter k 100812973985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2373: u = 3235 + 2373*16384 = 38882467, B = 22396301074, arrivals 182/228. -/
theorem cell13_arrivals :
    iter 182 22396301074 = 1 ∧ iter 228 201566709665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22396301074 ↔ P 201566709665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 22396301074 = iter 227 201566709665 := by
  decide +kernel
/-- Cell 14 at j = 2373: u = 11427 + 2373*32768 = 77769891, B = 44795457298, arrivals 229/99. -/
theorem cell14_arrivals :
    iter 229 44795457298 = 1 ∧ iter 99 403159115681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44795457298 ↔ P 403159115681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 44795457298 = iter 228 403159115681 := by
  decide +kernel
/-- Cell 16 at j = 2373: u = 27811 + 2373*131072 = 311061667, B = 179171520274, arrivals 231/142. -/
theorem cell16_arrivals :
    iter 231 179171520274 = 1 ∧ iter 142 1612543682465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179171520274 ↔ P 1612543682465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 179171520274 ≠ iter k 1612543682465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2373: u = 224419 + 2373*262144 = 622292131, B = 358440267538, arrivals 159/148. -/
theorem cell17_arrivals :
    iter 159 358440267538 = 1 ∧ iter 148 3225962407841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358440267538 ↔ P 3225962407841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 358440267538 ≠ iter k 3225962407841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2373: u = 93347 + 2373*524288 = 1244228771, B = 716675772178, arrivals 160/260. -/
theorem cell18_arrivals :
    iter 160 716675772178 = 1 ∧ iter 260 6450081949601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716675772178 ↔ P 6450081949601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 259, value 2. -/
theorem cell18_meet : iter 259 716675772178 = iter 259 6450081949601 := by
  decide +kernel
/-- Cell 28 at j = 2373: u = 409824419 + 2373*452984832 = 1075342830755, B = 619397470514962, arrivals 149/238. -/
theorem cell28_arrivals :
    iter 149 619397470514962 = 1 ∧ iter 238 5574577234634657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619397470514962 ↔ P 5574577234634657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 619397470514962 ≠ iter k 5574577234634657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2373: [1, 2, 3, 4, 8, 9, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5468050 ≠ iter k 49212449 ∧
    iter k 10938898 ≠ iter k 98450081 ∧
    iter k 21875986 ≠ iter k 196883873 ∧
    iter k 43750162 ≠ iter k 393751457 ∧
    iter k 700067602 ≠ iter k 6300608417 ∧
    iter k 1400041234 ≠ iter k 12600371105 ∧
    iter k 11201441554 ≠ iter k 100812973985 ∧
    iter k 179171520274 ≠ iter k 1612543682465 ∧
    iter k 358440267538 ≠ iter k 3225962407841 ∧
    iter k 619397470514962 ≠ iter k 5574577234634657 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2373
