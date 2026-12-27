set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 976.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 976, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 976 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 976.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ976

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










/-- Cell 0 at j = 976: u = 0 + 976*2 = 1952, B = 1124434, arrivals 90/144. -/
theorem cell0_arrivals :
    iter 90 1124434 = 1 ∧ iter 144 10119905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124434 ↔ P 10119905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 1124434 = iter 143 10119905 := by
  decide +kernel
/-- Cell 1 at j = 976: u = 1 + 976*4 = 3905, B = 2249362, arrivals 75/164. -/
theorem cell1_arrivals :
    iter 75 2249362 = 1 ∧ iter 164 20244257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2249362 ↔ P 20244257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2249362 ≠ iter k 20244257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 976: u = 7 + 976*8 = 7815, B = 4501522, arrivals 203/138. -/
theorem cell2_arrivals :
    iter 203 4501522 = 1 ∧ iter 138 40513697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4501522 ↔ P 40513697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4501522 ≠ iter k 40513697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 976: u = 11 + 976*16 = 15627, B = 9001234, arrivals 166/147. -/
theorem cell3_arrivals :
    iter 166 9001234 = 1 ∧ iter 147 81011105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9001234 ↔ P 81011105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9001234 ≠ iter k 81011105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 976: u = 19 + 976*32 = 31251, B = 18000658, arrivals 121/167. -/
theorem cell4_arrivals :
    iter 121 18000658 = 1 ∧ iter 167 162005921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18000658 ↔ P 162005921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 18000658 = iter 166 162005921 := by
  decide +kernel
/-- Cell 5 at j = 976: u = 3 + 976*64 = 62467, B = 35981074, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 35981074 = 1 ∧ iter 168 323829665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35981074 ↔ P 323829665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 47. -/
theorem cell5_meet : iter 102 35981074 = iter 102 323829665 := by
  decide +kernel
/-- Cell 6 at j = 976: u = 99 + 976*128 = 125027, B = 72015634, arrivals 169/161. -/
theorem cell6_arrivals :
    iter 169 72015634 = 1 ∧ iter 161 648140705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72015634 ↔ P 648140705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 72015634 = iter 168 648140705 := by
  decide +kernel
/-- Cell 7 at j = 976: u = 35 + 976*256 = 249891, B = 143937298, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 143937298 = 1 ∧ iter 81 1295435681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143937298 ↔ P 1295435681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14409983. -/
theorem cell7_meet : iter 16 143937298 = iter 16 1295435681 := by
  decide +kernel
/-- Cell 8 at j = 976: u = 419 + 976*512 = 500131, B = 288075538, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 288075538 = 1 ∧ iter 166 2592679841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288075538 ↔ P 2592679841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 21630062. -/
theorem cell8_meet : iter 18 288075538 = iter 18 2592679841 := by
  decide +kernel
/-- Cell 9 at j = 976: u = 675 + 976*1024 = 1000099, B = 576057106, arrivals 172/99. -/
theorem cell9_arrivals :
    iter 172 576057106 = 1 ∧ iter 99 5184513953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576057106 ↔ P 5184513953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 576057106 ≠ iter k 5184513953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 976: u = 163 + 976*2048 = 1999011, B = 1151430418, arrivals 173/154. -/
theorem cell10_arrivals :
    iter 173 1151430418 = 1 ∧ iter 154 10362873761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151430418 ↔ P 10362873761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1151430418 ≠ iter k 10362873761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 976: u = 1187 + 976*4096 = 3998883, B = 2303356690, arrivals 193/117. -/
theorem cell11_arrivals :
    iter 193 2303356690 = 1 ∧ iter 117 20730210209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2303356690 ↔ P 20730210209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 2303356690 = iter 192 20730210209 := by
  decide +kernel
/-- Cell 12 at j = 976: u = 7331 + 976*8192 = 8002723, B = 4609568530, arrivals 86/175. -/
theorem cell12_arrivals :
    iter 86 4609568530 = 1 ∧ iter 175 41486116769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4609568530 ↔ P 41486116769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4609568530 ≠ iter k 41486116769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 976: u = 3235 + 976*16384 = 15994019, B = 9212555026, arrivals 195/176. -/
theorem cell13_arrivals :
    iter 195 9212555026 = 1 ∧ iter 176 82912995233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9212555026 ↔ P 82912995233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9212555026 ≠ iter k 82912995233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 976: u = 11427 + 976*32768 = 31992995, B = 18427965202, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 18427965202 = 1 ∧ iter 158 165851686817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18427965202 ↔ P 165851686817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 8217983. -/
theorem cell14_meet : iter 46 18427965202 = iter 46 165851686817 := by
  decide +kernel
/-- Cell 16 at j = 976: u = 27811 + 976*131072 = 127954083, B = 73701551890, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 73701551890 = 1 ∧ iter 190 663313967009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73701551890 ↔ P 663313967009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 102827. -/
theorem cell16_meet : iter 67 73701551890 = iter 67 663313967009 := by
  decide +kernel
/-- Cell 17 at j = 976: u = 224419 + 976*262144 = 256076963, B = 147500330770, arrivals 161/153. -/
theorem cell17_arrivals :
    iter 161 147500330770 = 1 ∧ iter 153 1327502976929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147500330770 ↔ P 1327502976929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 147500330770 = iter 160 1327502976929 := by
  decide +kernel
/-- Cell 18 at j = 976: u = 93347 + 976*524288 = 511798435, B = 294795898642, arrivals 208/200. -/
theorem cell18_arrivals :
    iter 208 294795898642 = 1 ∧ iter 200 2653163087777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294795898642 ↔ P 2653163087777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 294795898642 = iter 207 2653163087777 := by
  decide +kernel
/-- Cell 28 at j = 976: u = 409824419 + 976*452984832 = 442523020451, B = 254893259779858, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 254893259779858 = 1 ∧ iter 224 2294039338018721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254893259779858 ↔ P 2294039338018721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 1350245018. -/
theorem cell28_meet : iter 73 254893259779858 = iter 73 2294039338018721 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 976: [1, 2, 3, 9, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2249362 ≠ iter k 20244257 ∧
    iter k 4501522 ≠ iter k 40513697 ∧
    iter k 9001234 ≠ iter k 81011105 ∧
    iter k 576057106 ≠ iter k 5184513953 ∧
    iter k 1151430418 ≠ iter k 10362873761 ∧
    iter k 4609568530 ≠ iter k 41486116769 ∧
    iter k 9212555026 ≠ iter k 82912995233 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ976
