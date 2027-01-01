set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3602.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3602, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3602 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3602.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3602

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










/-- Cell 0 at j = 3602: u = 0 + 3602*2 = 7204, B = 4149586, arrivals 122/138. -/
theorem cell0_arrivals :
    iter 122 4149586 = 1 ∧ iter 138 37346273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4149586 ↔ P 37346273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4149586 = iter 137 37346273 := by
  decide +kernel
/-- Cell 1 at j = 3602: u = 1 + 3602*4 = 14409, B = 8299666, arrivals 169/177. -/
theorem cell1_arrivals :
    iter 169 8299666 = 1 ∧ iter 177 74696993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8299666 ↔ P 74696993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8299666 = iter 176 74696993 := by
  decide +kernel
/-- Cell 2 at j = 3602: u = 7 + 3602*8 = 28823, B = 16602130, arrivals 132/178. -/
theorem cell2_arrivals :
    iter 132 16602130 = 1 ∧ iter 178 149419169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16602130 ↔ P 149419169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 16602130 = iter 177 149419169 := by
  decide +kernel
/-- Cell 3 at j = 3602: u = 11 + 3602*16 = 57643, B = 33202450, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 33202450 = 1 ∧ iter 179 298822049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33202450 ↔ P 298822049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 112439. -/
theorem cell3_meet : iter 51 33202450 = iter 51 298822049 := by
  decide +kernel
/-- Cell 4 at j = 3602: u = 19 + 3602*32 = 115283, B = 66403090, arrivals 58/110. -/
theorem cell4_arrivals :
    iter 58 66403090 = 1 ∧ iter 110 597627809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66403090 ↔ P 597627809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 66403090 = iter 109 597627809 := by
  decide +kernel
/-- Cell 5 at j = 3602: u = 3 + 3602*64 = 230531, B = 132785938, arrivals 192/143. -/
theorem cell5_arrivals :
    iter 192 132785938 = 1 ∧ iter 143 1195073441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132785938 ↔ P 1195073441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132785938 ≠ iter k 1195073441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3602: u = 99 + 3602*128 = 461155, B = 265625362, arrivals 182/212. -/
theorem cell6_arrivals :
    iter 182 265625362 = 1 ∧ iter 212 2390628257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265625362 ↔ P 2390628257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 265625362 = iter 211 2390628257 := by
  decide +kernel
/-- Cell 7 at j = 3602: u = 35 + 3602*256 = 922147, B = 531156754, arrivals 175/137. -/
theorem cell7_arrivals :
    iter 175 531156754 = 1 ∧ iter 137 4780410785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531156754 ↔ P 4780410785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 531156754 = iter 174 4780410785 := by
  decide +kernel
/-- Cell 8 at j = 3602: u = 419 + 3602*512 = 1844643, B = 1062514450, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1062514450 = 1 ∧ iter 119 9562630049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062514450 ↔ P 9562630049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 179501771. -/
theorem cell8_meet : iter 20 1062514450 = iter 20 9562630049 := by
  decide +kernel
/-- Cell 9 at j = 3602: u = 675 + 3602*1024 = 3689123, B = 2124934930, arrivals 101/196. -/
theorem cell9_arrivals :
    iter 101 2124934930 = 1 ∧ iter 196 19124414369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2124934930 ↔ P 19124414369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2124934930 ≠ iter k 19124414369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3602: u = 163 + 3602*2048 = 7377059, B = 4249186066, arrivals 102/148. -/
theorem cell10_arrivals :
    iter 102 4249186066 = 1 ∧ iter 148 38242674593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4249186066 ↔ P 38242674593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4249186066 = iter 147 38242674593 := by
  decide +kernel
/-- Cell 11 at j = 3602: u = 1187 + 3602*4096 = 14754979, B = 8498867986, arrivals 217/217. -/
theorem cell11_arrivals :
    iter 217 8498867986 = 1 ∧ iter 217 76489811873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8498867986 ↔ P 76489811873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 1381485800. -/
theorem cell11_meet : iter 47 8498867986 = iter 47 76489811873 := by
  decide +kernel
/-- Cell 12 at j = 3602: u = 7331 + 3602*8192 = 29514915, B = 17000591122, arrivals 150/123. -/
theorem cell12_arrivals :
    iter 150 17000591122 = 1 ∧ iter 123 153005320097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17000591122 ↔ P 153005320097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17000591122 ≠ iter k 153005320097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3602: u = 3235 + 3602*16384 = 59018403, B = 33994600210, arrivals 219/143. -/
theorem cell13_arrivals :
    iter 219 33994600210 = 1 ∧ iter 143 305951401889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33994600210 ↔ P 305951401889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 33994600210 = iter 218 305951401889 := by
  decide +kernel
/-- Cell 14 at j = 3602: u = 11427 + 3602*32768 = 118041763, B = 67992055570, arrivals 144/220. -/
theorem cell14_arrivals :
    iter 144 67992055570 = 1 ∧ iter 220 611928500129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67992055570 ↔ P 611928500129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 67992055570 = iter 219 611928500129 := by
  decide +kernel
/-- Cell 16 at j = 3602: u = 27811 + 3602*131072 = 472149155, B = 271957913362, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 271957913362 = 1 ∧ iter 154 2447621220257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271957913362 ↔ P 2447621220257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 2276570. -/
theorem cell16_meet : iter 66 271957913362 = iter 66 2447621220257 := by
  decide +kernel
/-- Cell 17 at j = 3602: u = 224419 + 3602*262144 = 944467107, B = 544013053714, arrivals 128/155. -/
theorem cell17_arrivals :
    iter 128 544013053714 = 1 ∧ iter 155 4896117483425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544013053714 ↔ P 4896117483425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 544013053714 ≠ iter k 4896117483425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3602: u = 93347 + 3602*524288 = 1888578723, B = 1087821344530, arrivals 224/156. -/
theorem cell18_arrivals :
    iter 224 1087821344530 = 1 ∧ iter 156 9790392100769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087821344530 ↔ P 9790392100769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1087821344530 = iter 223 9790392100769 := by
  decide +kernel
/-- Cell 28 at j = 3602: u = 409824419 + 3602*452984832 = 1632061189283, B = 940067245027090, arrivals 302/302. -/
theorem cell28_arrivals :
    iter 302 940067245027090 = 1 ∧ iter 302 8460605205243809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940067245027090 ↔ P 8460605205243809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 2523877643. -/
theorem cell28_meet : iter 93 940067245027090 = iter 93 8460605205243809 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3602: [5, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 132785938 ≠ iter k 1195073441 ∧
    iter k 2124934930 ≠ iter k 19124414369 ∧
    iter k 17000591122 ≠ iter k 153005320097 ∧
    iter k 544013053714 ≠ iter k 4896117483425 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3602
