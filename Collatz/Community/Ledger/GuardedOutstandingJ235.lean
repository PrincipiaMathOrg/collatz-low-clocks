set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 235.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 235, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 235 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 235.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ235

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










/-- Cell 0 at j = 235: u = 0 + 235*2 = 470, B = 270802, arrivals 134/134. -/
theorem cell0_arrivals :
    iter 134 270802 = 1 ∧ iter 134 2437217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270802 ↔ P 2437217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 10307. -/
theorem cell0_meet : iter 38 270802 = iter 38 2437217 := by
  decide +kernel
/-- Cell 1 at j = 235: u = 1 + 235*4 = 941, B = 542098, arrivals 108/181. -/
theorem cell1_arrivals :
    iter 108 542098 = 1 ∧ iter 181 4878881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542098 ↔ P 4878881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 542098 ≠ iter k 4878881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 235: u = 7 + 235*8 = 1887, B = 1086994, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 1086994 = 1 ∧ iter 79 9782945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086994 ↔ P 9782945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 7757. -/
theorem cell2_meet : iter 42 1086994 = iter 42 9782945 := by
  decide +kernel
/-- Cell 3 at j = 235: u = 11 + 235*16 = 3771, B = 2172178, arrivals 137/156. -/
theorem cell3_arrivals :
    iter 137 2172178 = 1 ∧ iter 156 19549601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2172178 ↔ P 19549601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2172178 ≠ iter k 19549601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 235: u = 19 + 235*32 = 7539, B = 4342546, arrivals 119/157. -/
theorem cell4_arrivals :
    iter 119 4342546 = 1 ∧ iter 157 39082913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4342546 ↔ P 39082913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 4342546 = iter 156 39082913 := by
  decide +kernel
/-- Cell 5 at j = 235: u = 3 + 235*64 = 15043, B = 8664850, arrivals 82/82. -/
theorem cell5_arrivals :
    iter 82 8664850 = 1 ∧ iter 82 77983649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8664850 ↔ P 77983649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 4689596. -/
theorem cell5_meet : iter 31 8664850 = iter 31 77983649 := by
  decide +kernel
/-- Cell 6 at j = 235: u = 99 + 235*128 = 30179, B = 17383186, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 17383186 = 1 ∧ iter 83 156448673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17383186 ↔ P 156448673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 46514. -/
theorem cell6_meet : iter 45 17383186 = iter 45 156448673 := by
  decide +kernel
/-- Cell 7 at j = 235: u = 35 + 235*256 = 60195, B = 34672402, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 34672402 = 1 ∧ iter 122 312051617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34672402 ↔ P 312051617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 17572727. -/
theorem cell7_meet : iter 20 34672402 = iter 20 312051617 := by
  decide +kernel
/-- Cell 8 at j = 235: u = 419 + 235*512 = 120739, B = 69545746, arrivals 85/123. -/
theorem cell8_arrivals :
    iter 85 69545746 = 1 ∧ iter 123 625911713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69545746 ↔ P 625911713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 69545746 = iter 122 625911713 := by
  decide +kernel
/-- Cell 9 at j = 235: u = 675 + 235*1024 = 241315, B = 138997522, arrivals 86/151. -/
theorem cell9_arrivals :
    iter 86 138997522 = 1 ∧ iter 151 1250977697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138997522 ↔ P 1250977697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 138997522 ≠ iter k 1250977697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 235: u = 163 + 235*2048 = 481443, B = 277311250, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 277311250 = 1 ∧ iter 109 2495801249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277311250 ↔ P 2495801249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 497. -/
theorem cell10_meet : iter 92 277311250 = iter 92 2495801249 := by
  decide +kernel
/-- Cell 11 at j = 235: u = 1187 + 235*4096 = 963747, B = 555118354, arrivals 126/259. -/
theorem cell11_arrivals :
    iter 126 555118354 = 1 ∧ iter 259 4996065185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555118354 ↔ P 4996065185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 555118354 ≠ iter k 4996065185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 235: u = 7331 + 235*8192 = 1932451, B = 1113091858, arrivals 146/146. -/
theorem cell12_arrivals :
    iter 146 1113091858 = 1 ∧ iter 146 10017826721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113091858 ↔ P 10017826721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 2091764. -/
theorem cell12_meet : iter 36 1113091858 = iter 36 10017826721 := by
  decide +kernel
/-- Cell 13 at j = 235: u = 3235 + 235*16384 = 3853475, B = 2219601682, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 2219601682 = 1 ∧ iter 185 19976415137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2219601682 ↔ P 19976415137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 1307. -/
theorem cell13_meet : iter 73 2219601682 = iter 73 19976415137 := by
  decide +kernel
/-- Cell 14 at j = 235: u = 11427 + 235*32768 = 7711907, B = 4442058514, arrivals 156/129. -/
theorem cell14_arrivals :
    iter 156 4442058514 = 1 ∧ iter 129 39978526625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4442058514 ↔ P 39978526625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4442058514 ≠ iter k 39978526625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 235: u = 27811 + 235*131072 = 30829731, B = 17757925138, arrivals 131/169. -/
theorem cell16_arrivals :
    iter 131 17757925138 = 1 ∧ iter 169 159821326241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17757925138 ↔ P 159821326241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 17757925138 = iter 168 159821326241 := by
  decide +kernel
/-- Cell 17 at j = 235: u = 224419 + 235*262144 = 61828259, B = 35613077266, arrivals 132/235. -/
theorem cell17_arrivals :
    iter 132 35613077266 = 1 ∧ iter 235 320517695393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35613077266 ↔ P 320517695393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 35613077266 ≠ iter k 320517695393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 235: u = 93347 + 235*524288 = 123301027, B = 71021391634, arrivals 144/163. -/
theorem cell18_arrivals :
    iter 144 71021391634 = 1 ∧ iter 163 639192524705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71021391634 ↔ P 639192524705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 71021391634 ≠ iter k 639192524705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 235: u = 409824419 + 235*452984832 = 106861259939, B = 61552085724946, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 61552085724946 = 1 ∧ iter 195 553968771524513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61552085724946 ↔ P 553968771524513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 2061018776. -/
theorem cell28_meet : iter 64 61552085724946 = iter 64 553968771524513 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 235: [1, 3, 9, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 542098 ≠ iter k 4878881 ∧
    iter k 2172178 ≠ iter k 19549601 ∧
    iter k 138997522 ≠ iter k 1250977697 ∧
    iter k 555118354 ≠ iter k 4996065185 ∧
    iter k 4442058514 ≠ iter k 39978526625 ∧
    iter k 35613077266 ≠ iter k 320517695393 ∧
    iter k 71021391634 ≠ iter k 639192524705 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ235
