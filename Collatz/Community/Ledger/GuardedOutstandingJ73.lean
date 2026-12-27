set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 73.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 73, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 73 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 73.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ73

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










/-- Cell 0 at j = 73: u = 0 + 73*2 = 146, B = 84178, arrivals 118/88. -/
theorem cell0_arrivals :
    iter 118 84178 = 1 ∧ iter 88 757601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84178 ↔ P 757601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 84178 = iter 117 757601 := by
  decide +kernel
/-- Cell 1 at j = 73: u = 1 + 73*4 = 293, B = 168850, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 168850 = 1 ∧ iter 73 1519649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168850 ↔ P 1519649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 20. -/
theorem cell1_meet : iter 67 168850 = iter 67 1519649 := by
  decide +kernel
/-- Cell 2 at j = 73: u = 7 + 73*8 = 591, B = 340498, arrivals 71/71. -/
theorem cell2_arrivals :
    iter 71 340498 = 1 ∧ iter 71 3064481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340498 ↔ P 3064481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 641. -/
theorem cell2_meet : iter 36 340498 = iter 36 3064481 := by
  decide +kernel
/-- Cell 3 at j = 73: u = 11 + 73*16 = 1179, B = 679186, arrivals 91/129. -/
theorem cell3_arrivals :
    iter 91 679186 = 1 ∧ iter 129 6112673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679186 ↔ P 6112673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 679186 = iter 128 6112673 := by
  decide +kernel
/-- Cell 4 at j = 73: u = 19 + 73*32 = 2355, B = 1356562, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 1356562 = 1 ∧ iter 92 12209057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1356562 ↔ P 12209057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 40790. -/
theorem cell4_meet : iter 32 1356562 = iter 32 12209057 := by
  decide +kernel
/-- Cell 5 at j = 73: u = 3 + 73*64 = 4675, B = 2692882, arrivals 96/169. -/
theorem cell5_arrivals :
    iter 96 2692882 = 1 ∧ iter 169 24235937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2692882 ↔ P 24235937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2692882 ≠ iter k 24235937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 73: u = 99 + 73*128 = 9443, B = 5439250, arrivals 189/189. -/
theorem cell6_arrivals :
    iter 189 5439250 = 1 ∧ iter 189 48953249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5439250 ↔ P 48953249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 918911. -/
theorem cell6_meet : iter 20 5439250 = iter 20 48953249 := by
  decide +kernel
/-- Cell 7 at j = 73: u = 35 + 73*256 = 18723, B = 10784530, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 10784530 = 1 ∧ iter 79 97060769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10784530 ↔ P 97060769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1619507. -/
theorem cell7_meet : iter 17 10784530 = iter 17 97060769 := by
  decide +kernel
/-- Cell 8 at j = 73: u = 419 + 73*512 = 37795, B = 21770002, arrivals 64/64. -/
theorem cell8_arrivals :
    iter 64 21770002 = 1 ∧ iter 64 195930017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21770002 ↔ P 195930017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 1225946. -/
theorem cell8_meet : iter 20 21770002 = iter 20 195930017 := by
  decide +kernel
/-- Cell 9 at j = 73: u = 675 + 73*1024 = 75427, B = 43446034, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 43446034 = 1 ∧ iter 154 391014305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43446034 ↔ P 391014305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 1223300. -/
theorem cell9_meet : iter 21 43446034 = iter 21 391014305 := by
  decide +kernel
/-- Cell 10 at j = 73: u = 163 + 73*2048 = 149667, B = 86208274, arrivals 174/193. -/
theorem cell10_arrivals :
    iter 174 86208274 = 1 ∧ iter 193 775874465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86208274 ↔ P 775874465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 86208274 ≠ iter k 775874465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 73: u = 1187 + 73*4096 = 300195, B = 172912402, arrivals 156/72. -/
theorem cell11_arrivals :
    iter 156 172912402 = 1 ∧ iter 72 1556211617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172912402 ↔ P 1556211617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 172912402 = iter 155 1556211617 := by
  decide +kernel
/-- Cell 12 at j = 73: u = 7331 + 73*8192 = 605347, B = 348679954, arrivals 119/222. -/
theorem cell12_arrivals :
    iter 119 348679954 = 1 ∧ iter 222 3138119585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348679954 ↔ P 3138119585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 348679954 ≠ iter k 3138119585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 73: u = 3235 + 73*16384 = 1199267, B = 690777874, arrivals 158/169. -/
theorem cell13_arrivals :
    iter 158 690777874 = 1 ∧ iter 169 6217000865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690777874 ↔ P 6217000865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 690777874 ≠ iter k 6217000865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 73: u = 11427 + 73*32768 = 2403491, B = 1384410898, arrivals 75/121. -/
theorem cell14_arrivals :
    iter 75 1384410898 = 1 ∧ iter 121 12459698081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1384410898 ↔ P 12459698081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 120, value 2. -/
theorem cell14_meet : iter 120 1384410898 = iter 120 12459698081 := by
  decide +kernel
/-- Cell 16 at j = 73: u = 27811 + 73*131072 = 9596067, B = 5527334674, arrivals 77/123. -/
theorem cell16_arrivals :
    iter 77 5527334674 = 1 ∧ iter 123 49746012065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5527334674 ↔ P 49746012065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 2. -/
theorem cell16_meet : iter 122 5527334674 = iter 122 49746012065 := by
  decide +kernel
/-- Cell 17 at j = 73: u = 224419 + 73*262144 = 19360931, B = 11151896338, arrivals 124/143. -/
theorem cell17_arrivals :
    iter 124 11151896338 = 1 ∧ iter 143 100367067041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11151896338 ↔ P 100367067041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 11151896338 ≠ iter k 100367067041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 73: u = 93347 + 73*524288 = 38366371, B = 22099029778, arrivals 106/174. -/
theorem cell18_arrivals :
    iter 106 22099029778 = 1 ∧ iter 174 198891268001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22099029778 ↔ P 198891268001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 22099029778 = iter 173 198891268001 := by
  decide +kernel
/-- Cell 28 at j = 73: u = 409824419 + 73*452984832 = 33477717155, B = 19283165081362, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 19283165081362 = 1 ∧ iter 233 173548485732257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19283165081362 ↔ P 173548485732257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 30575501669. -/
theorem cell28_meet : iter 41 19283165081362 = iter 41 173548485732257 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 73: [5, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2692882 ≠ iter k 24235937 ∧
    iter k 86208274 ≠ iter k 775874465 ∧
    iter k 348679954 ≠ iter k 3138119585 ∧
    iter k 690777874 ≠ iter k 6217000865 ∧
    iter k 11151896338 ≠ iter k 100367067041 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ73
