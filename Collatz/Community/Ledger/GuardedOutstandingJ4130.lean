set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4130.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4130, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4130 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4130.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4130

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










/-- Cell 0 at j = 4130: u = 0 + 4130*2 = 8260, B = 4757842, arrivals 135/165. -/
theorem cell0_arrivals :
    iter 135 4757842 = 1 ∧ iter 165 42820577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4757842 ↔ P 42820577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4757842 = iter 164 42820577 := by
  decide +kernel
/-- Cell 1 at j = 4130: u = 1 + 4130*4 = 16521, B = 9516178, arrivals 101/117. -/
theorem cell1_arrivals :
    iter 101 9516178 = 1 ∧ iter 117 85645601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9516178 ↔ P 85645601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 9516178 = iter 116 85645601 := by
  decide +kernel
/-- Cell 2 at j = 4130: u = 7 + 4130*8 = 33047, B = 19035154, arrivals 110/137. -/
theorem cell2_arrivals :
    iter 110 19035154 = 1 ∧ iter 137 171316385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19035154 ↔ P 171316385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19035154 ≠ iter k 171316385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4130: u = 11 + 4130*16 = 66091, B = 38068498, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 38068498 = 1 ∧ iter 138 342616481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38068498 ↔ P 342616481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 4578545. -/
theorem cell3_meet : iter 30 38068498 = iter 30 342616481 := by
  decide +kernel
/-- Cell 4 at j = 4130: u = 19 + 4130*32 = 132179, B = 76135186, arrivals 177/169. -/
theorem cell4_arrivals :
    iter 177 76135186 = 1 ∧ iter 169 685216673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76135186 ↔ P 685216673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 76135186 = iter 176 685216673 := by
  decide +kernel
/-- Cell 5 at j = 4130: u = 3 + 4130*64 = 264323, B = 152250130, arrivals 197/75. -/
theorem cell5_arrivals :
    iter 197 152250130 = 1 ∧ iter 75 1370251169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152250130 ↔ P 1370251169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 152250130 = iter 196 1370251169 := by
  decide +kernel
/-- Cell 6 at j = 4130: u = 99 + 4130*128 = 528739, B = 304553746, arrivals 90/160. -/
theorem cell6_arrivals :
    iter 90 304553746 = 1 ∧ iter 160 2740983713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304553746 ↔ P 2740983713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 304553746 = iter 159 2740983713 := by
  decide +kernel
/-- Cell 7 at j = 4130: u = 35 + 4130*256 = 1057315, B = 609013522, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 609013522 = 1 ∧ iter 123 5481121697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609013522 ↔ P 5481121697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 54, value 85934. -/
theorem cell7_meet : iter 54 609013522 = iter 54 5481121697 := by
  decide +kernel
/-- Cell 8 at j = 4130: u = 419 + 4130*512 = 2114979, B = 1218227986, arrivals 189/97. -/
theorem cell8_arrivals :
    iter 189 1218227986 = 1 ∧ iter 97 10964051873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218227986 ↔ P 10964051873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 188, value 2. -/
theorem cell8_meet : iter 188 1218227986 = iter 188 10964051873 := by
  decide +kernel
/-- Cell 9 at j = 4130: u = 675 + 4130*1024 = 4229795, B = 2436362002, arrivals 98/190. -/
theorem cell9_arrivals :
    iter 98 2436362002 = 1 ∧ iter 190 21927258017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2436362002 ↔ P 21927258017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 2436362002 = iter 189 21927258017 := by
  decide +kernel
/-- Cell 10 at j = 4130: u = 163 + 4130*2048 = 8458403, B = 4872040210, arrivals 126/221. -/
theorem cell10_arrivals :
    iter 126 4872040210 = 1 ∧ iter 221 43848361889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4872040210 ↔ P 43848361889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4872040210 ≠ iter k 43848361889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4130: u = 1187 + 4130*4096 = 16917667, B = 9744576274, arrivals 127/157. -/
theorem cell11_arrivals :
    iter 127 9744576274 = 1 ∧ iter 157 87701186465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9744576274 ↔ P 87701186465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9744576274 = iter 156 87701186465 := by
  decide +kernel
/-- Cell 12 at j = 4130: u = 7331 + 4130*8192 = 33840291, B = 19492007698, arrivals 193/193. -/
theorem cell12_arrivals :
    iter 193 19492007698 = 1 ∧ iter 193 175428069281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19492007698 ↔ P 175428069281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 107, value 62876. -/
theorem cell12_meet : iter 107 19492007698 = iter 107 175428069281 := by
  decide +kernel
/-- Cell 13 at j = 4130: u = 3235 + 4130*16384 = 67669155, B = 38977433362, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 38977433362 = 1 ∧ iter 197 350796900257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38977433362 ↔ P 350796900257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 108619481. -/
theorem cell13_meet : iter 102 38977433362 = iter 102 350796900257 := by
  decide +kernel
/-- Cell 14 at j = 4130: u = 11427 + 4130*32768 = 135343267, B = 77957721874, arrivals 168/187. -/
theorem cell14_arrivals :
    iter 168 77957721874 = 1 ∧ iter 187 701619496865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77957721874 ↔ P 701619496865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77957721874 ≠ iter k 701619496865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4130: u = 27811 + 4130*131072 = 541355171, B = 311820578578, arrivals 170/151. -/
theorem cell16_arrivals :
    iter 170 311820578578 = 1 ∧ iter 151 2806385207201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311820578578 ↔ P 2806385207201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 311820578578 ≠ iter k 2806385207201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4130: u = 224419 + 4130*262144 = 1082879139, B = 623738384146, arrivals 198/198. -/
theorem cell17_arrivals :
    iter 198 623738384146 = 1 ∧ iter 198 5613645457313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623738384146 ↔ P 5613645457313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 63, value 125312069. -/
theorem cell17_meet : iter 63 623738384146 = iter 63 5613645457313 := by
  decide +kernel
/-- Cell 18 at j = 4130: u = 93347 + 4130*524288 = 2165402787, B = 1247272005394, arrivals 172/332. -/
theorem cell18_arrivals :
    iter 172 1247272005394 = 1 ∧ iter 332 11225448048545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247272005394 ↔ P 11225448048545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 331, value 2. -/
theorem cell18_meet : iter 331 1247272005394 = iter 331 11225448048545 := by
  decide +kernel
/-- Cell 28 at j = 4130: u = 409824419 + 4130*452984832 = 1871237180579, B = 1077832616013586, arrivals 196/226. -/
theorem cell28_arrivals :
    iter 196 1077832616013586 = 1 ∧ iter 226 9700493544122273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077832616013586 ↔ P 9700493544122273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 1077832616013586 = iter 225 9700493544122273 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4130: [2, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19035154 ≠ iter k 171316385 ∧
    iter k 4872040210 ≠ iter k 43848361889 ∧
    iter k 77957721874 ≠ iter k 701619496865 ∧
    iter k 311820578578 ≠ iter k 2806385207201 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4130
