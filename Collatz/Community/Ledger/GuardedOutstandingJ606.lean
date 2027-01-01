set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 606.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 606, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 606 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 606.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ606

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










/-- Cell 0 at j = 606: u = 0 + 606*2 = 1212, B = 698194, arrivals 186/110. -/
theorem cell0_arrivals :
    iter 186 698194 = 1 ∧ iter 110 6283745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698194 ↔ P 6283745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 185, value 2. -/
theorem cell0_meet : iter 185 698194 = iter 185 6283745 := by
  decide +kernel
/-- Cell 1 at j = 606: u = 1 + 606*4 = 2425, B = 1396882, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 1396882 = 1 ∧ iter 119 12571937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1396882 ↔ P 12571937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 344. -/
theorem cell1_meet : iter 96 1396882 = iter 96 12571937 := by
  decide +kernel
/-- Cell 2 at j = 606: u = 7 + 606*8 = 4855, B = 2796562, arrivals 112/123. -/
theorem cell2_arrivals :
    iter 112 2796562 = 1 ∧ iter 123 25169057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2796562 ↔ P 25169057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2796562 ≠ iter k 25169057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 606: u = 11 + 606*16 = 9707, B = 5591314, arrivals 94/121. -/
theorem cell3_arrivals :
    iter 94 5591314 = 1 ∧ iter 121 50321825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5591314 ↔ P 50321825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5591314 ≠ iter k 50321825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 606: u = 19 + 606*32 = 19411, B = 11180818, arrivals 114/179. -/
theorem cell4_arrivals :
    iter 114 11180818 = 1 ∧ iter 179 100627361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11180818 ↔ P 100627361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11180818 ≠ iter k 100627361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 606: u = 3 + 606*64 = 38787, B = 22341394, arrivals 96/115. -/
theorem cell5_arrivals :
    iter 96 22341394 = 1 ∧ iter 115 201072545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22341394 ↔ P 201072545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22341394 ≠ iter k 201072545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 606: u = 99 + 606*128 = 77667, B = 44736274, arrivals 154/116. -/
theorem cell6_arrivals :
    iter 154 44736274 = 1 ∧ iter 116 402626465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44736274 ↔ P 402626465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 44736274 = iter 153 402626465 := by
  decide +kernel
/-- Cell 7 at j = 606: u = 35 + 606*256 = 155171, B = 89378578, arrivals 63/117. -/
theorem cell7_arrivals :
    iter 63 89378578 = 1 ∧ iter 117 804407201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89378578 ↔ P 804407201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 89378578 = iter 116 804407201 := by
  decide +kernel
/-- Cell 8 at j = 606: u = 419 + 606*512 = 310691, B = 178958098, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 178958098 = 1 ∧ iter 118 1610622881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178958098 ↔ P 1610622881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 20155520. -/
theorem cell8_meet : iter 19 178958098 = iter 19 1610622881 := by
  decide +kernel
/-- Cell 9 at j = 606: u = 675 + 606*1024 = 621219, B = 357822226, arrivals 100/179. -/
theorem cell9_arrivals :
    iter 100 357822226 = 1 ∧ iter 179 3220400033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357822226 ↔ P 3220400033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 357822226 ≠ iter k 3220400033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 606: u = 163 + 606*2048 = 1241251, B = 714960658, arrivals 120/104. -/
theorem cell10_arrivals :
    iter 120 714960658 = 1 ∧ iter 104 6434645921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714960658 ↔ P 6434645921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 2. -/
theorem cell10_meet : iter 119 714960658 = iter 119 6434645921 := by
  decide +kernel
/-- Cell 11 at j = 606: u = 1187 + 606*4096 = 2483363, B = 1430417170, arrivals 140/140. -/
theorem cell11_arrivals :
    iter 140 1430417170 = 1 ∧ iter 140 12873754529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1430417170 ↔ P 12873754529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 11327600. -/
theorem cell11_meet : iter 26 1430417170 = iter 26 12873754529 := by
  decide +kernel
/-- Cell 12 at j = 606: u = 7331 + 606*8192 = 4971683, B = 2863689490, arrivals 122/160. -/
theorem cell12_arrivals :
    iter 122 2863689490 = 1 ∧ iter 160 25773205409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2863689490 ↔ P 25773205409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 2863689490 = iter 159 25773205409 := by
  decide +kernel
/-- Cell 13 at j = 606: u = 3235 + 606*16384 = 9931939, B = 5720796946, arrivals 272/272. -/
theorem cell13_arrivals :
    iter 272 5720796946 = 1 ∧ iter 272 51487172513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5720796946 ↔ P 51487172513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 151670. -/
theorem cell13_meet : iter 142 5720796946 = iter 142 51487172513 := by
  decide +kernel
/-- Cell 14 at j = 606: u = 11427 + 606*32768 = 19868835, B = 11444449042, arrivals 105/208. -/
theorem cell14_arrivals :
    iter 105 11444449042 = 1 ∧ iter 208 103000041377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11444449042 ↔ P 103000041377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11444449042 ≠ iter k 103000041377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 606: u = 27811 + 606*131072 = 79457443, B = 45767487250, arrivals 164/172. -/
theorem cell16_arrivals :
    iter 164 45767487250 = 1 ∧ iter 172 411907385249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45767487250 ↔ P 411907385249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 45767487250 = iter 171 411907385249 := by
  decide +kernel
/-- Cell 17 at j = 606: u = 224419 + 606*262144 = 159083683, B = 91632201490, arrivals 108/184. -/
theorem cell17_arrivals :
    iter 108 91632201490 = 1 ∧ iter 184 824689813409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91632201490 ↔ P 824689813409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 91632201490 = iter 183 824689813409 := by
  decide +kernel
/-- Cell 18 at j = 606: u = 93347 + 606*524288 = 317811875, B = 183059640082, arrivals 174/296. -/
theorem cell18_arrivals :
    iter 174 183059640082 = 1 ∧ iter 296 1647536760737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183059640082 ↔ P 1647536760737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 295, value 2. -/
theorem cell18_meet : iter 295 183059640082 = iter 295 1647536760737 := by
  decide +kernel
/-- Cell 28 at j = 606: u = 409824419 + 606*452984832 = 274918632611, B = 158353132384018, arrivals 171/179. -/
theorem cell28_arrivals :
    iter 171 158353132384018 = 1 ∧ iter 179 1425178191456161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158353132384018 ↔ P 1425178191456161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 178, value 2. -/
theorem cell28_meet : iter 178 158353132384018 = iter 178 1425178191456161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 606: [2, 3, 4, 5, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2796562 ≠ iter k 25169057 ∧
    iter k 5591314 ≠ iter k 50321825 ∧
    iter k 11180818 ≠ iter k 100627361 ∧
    iter k 22341394 ≠ iter k 201072545 ∧
    iter k 357822226 ≠ iter k 3220400033 ∧
    iter k 11444449042 ≠ iter k 103000041377 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ606
