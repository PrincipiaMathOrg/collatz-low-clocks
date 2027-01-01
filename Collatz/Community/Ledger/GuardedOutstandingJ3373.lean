set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3373.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3373, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3373 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3373.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3373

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










/-- Cell 0 at j = 3373: u = 0 + 3373*2 = 6746, B = 3885778, arrivals 65/149. -/
theorem cell0_arrivals :
    iter 65 3885778 = 1 ∧ iter 149 34972001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3885778 ↔ P 34972001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 3885778 = iter 148 34972001 := by
  decide +kernel
/-- Cell 1 at j = 3373: u = 1 + 3373*4 = 13493, B = 7772050, arrivals 180/180. -/
theorem cell1_arrivals :
    iter 180 7772050 = 1 ∧ iter 180 69948449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7772050 ↔ P 69948449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2855. -/
theorem cell1_meet : iter 97 7772050 = iter 97 69948449 := by
  decide +kernel
/-- Cell 2 at j = 3373: u = 7 + 3373*8 = 26991, B = 15546898, arrivals 70/170. -/
theorem cell2_arrivals :
    iter 70 15546898 = 1 ∧ iter 170 139922081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15546898 ↔ P 139922081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15546898 = iter 169 139922081 := by
  decide +kernel
/-- Cell 3 at j = 3373: u = 11 + 3373*16 = 53979, B = 31091986, arrivals 106/144. -/
theorem cell3_arrivals :
    iter 106 31091986 = 1 ∧ iter 144 279827873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31091986 ↔ P 279827873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 31091986 = iter 143 279827873 := by
  decide +kernel
/-- Cell 4 at j = 3373: u = 19 + 3373*32 = 107955, B = 62182162, arrivals 107/183. -/
theorem cell4_arrivals :
    iter 107 62182162 = 1 ∧ iter 183 559639457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62182162 ↔ P 559639457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 62182162 = iter 182 559639457 := by
  decide +kernel
/-- Cell 5 at j = 3373: u = 3 + 3373*64 = 215875, B = 124344082, arrivals 146/192. -/
theorem cell5_arrivals :
    iter 146 124344082 = 1 ∧ iter 192 1119096737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124344082 ↔ P 1119096737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 124344082 = iter 191 1119096737 := by
  decide +kernel
/-- Cell 6 at j = 3373: u = 99 + 3373*128 = 431843, B = 248741650, arrivals 109/147. -/
theorem cell6_arrivals :
    iter 109 248741650 = 1 ∧ iter 147 2238674849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248741650 ↔ P 2238674849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 248741650 = iter 146 2238674849 := by
  decide +kernel
/-- Cell 7 at j = 3373: u = 35 + 3373*256 = 863523, B = 497389330, arrivals 194/148. -/
theorem cell7_arrivals :
    iter 194 497389330 = 1 ∧ iter 148 4476503969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497389330 ↔ P 4476503969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 497389330 = iter 193 4476503969 := by
  decide +kernel
/-- Cell 8 at j = 3373: u = 419 + 3373*512 = 1727395, B = 994979602, arrivals 130/157. -/
theorem cell8_arrivals :
    iter 130 994979602 = 1 ∧ iter 157 8954816417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994979602 ↔ P 8954816417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 994979602 ≠ iter k 8954816417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3373: u = 675 + 3373*1024 = 3454627, B = 1989865234, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1989865234 = 1 ∧ iter 188 17908787105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1989865234 ↔ P 17908787105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 29915426. -/
theorem cell9_meet : iter 33 1989865234 = iter 33 17908787105 := by
  decide +kernel
/-- Cell 10 at j = 3373: u = 163 + 3373*2048 = 6908067, B = 3979046674, arrivals 127/189. -/
theorem cell10_arrivals :
    iter 127 3979046674 = 1 ∧ iter 189 35811420065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3979046674 ↔ P 35811420065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3979046674 = iter 188 35811420065 := by
  decide +kernel
/-- Cell 11 at j = 3373: u = 1187 + 3373*4096 = 13816995, B = 7958589202, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 7958589202 = 1 ∧ iter 144 71627302817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7958589202 ↔ P 71627302817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 4553174. -/
theorem cell11_meet : iter 71 7958589202 = iter 71 71627302817 := by
  decide +kernel
/-- Cell 12 at j = 3373: u = 7331 + 3373*8192 = 27638947, B = 15920033554, arrivals 80/229. -/
theorem cell12_arrivals :
    iter 80 15920033554 = 1 ∧ iter 229 143280301985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15920033554 ↔ P 143280301985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15920033554 ≠ iter k 143280301985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3373: u = 3235 + 3373*16384 = 55266467, B = 31833485074, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 31833485074 = 1 ∧ iter 162 286501365665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31833485074 ↔ P 286501365665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 17967062. -/
theorem cell13_meet : iter 52 31833485074 = iter 52 286501365665 := by
  decide +kernel
/-- Cell 14 at j = 3373: u = 11427 + 3373*32768 = 110537891, B = 63669825298, arrivals 147/231. -/
theorem cell14_arrivals :
    iter 147 63669825298 = 1 ∧ iter 231 573028427681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63669825298 ↔ P 573028427681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 63669825298 = iter 230 573028427681 := by
  decide +kernel
/-- Cell 16 at j = 3373: u = 27811 + 3373*131072 = 442133667, B = 254668992274, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 254668992274 = 1 ∧ iter 203 2292020930465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254668992274 ↔ P 2292020930465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 7985396. -/
theorem cell16_meet : iter 53 254668992274 = iter 53 2292020930465 := by
  decide +kernel
/-- Cell 17 at j = 3373: u = 224419 + 3373*262144 = 884436131, B = 509435211538, arrivals 166/166. -/
theorem cell17_arrivals :
    iter 166 509435211538 = 1 ∧ iter 166 4584916903841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509435211538 ↔ P 4584916903841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 71, value 32383550. -/
theorem cell17_meet : iter 71 509435211538 = iter 71 4584916903841 := by
  decide +kernel
/-- Cell 18 at j = 3373: u = 93347 + 3373*524288 = 1768516771, B = 1018665660178, arrivals 151/178. -/
theorem cell18_arrivals :
    iter 151 1018665660178 = 1 ∧ iter 178 9167990941601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018665660178 ↔ P 9167990941601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1018665660178 ≠ iter k 9167990941601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3373: u = 409824419 + 3373*452984832 = 1528327662755, B = 880316733746962, arrivals 172/240. -/
theorem cell28_arrivals :
    iter 172 880316733746962 = 1 ∧ iter 240 7922850603722657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880316733746962 ↔ P 7922850603722657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 880316733746962 = iter 239 7922850603722657 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3373: [8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 994979602 ≠ iter k 8954816417 ∧
    iter k 15920033554 ≠ iter k 143280301985 ∧
    iter k 1018665660178 ≠ iter k 9167990941601 :=
  ⟨cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3373
