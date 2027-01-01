set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2055.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2055, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2055 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2055.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2055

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










/-- Cell 0 at j = 2055: u = 0 + 2055*2 = 4110, B = 2367442, arrivals 83/256. -/
theorem cell0_arrivals :
    iter 83 2367442 = 1 ∧ iter 256 21306977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2367442 ↔ P 21306977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2367442 ≠ iter k 21306977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2055: u = 1 + 2055*4 = 8221, B = 4735378, arrivals 108/173. -/
theorem cell1_arrivals :
    iter 108 4735378 = 1 ∧ iter 173 42618401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4735378 ↔ P 42618401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4735378 ≠ iter k 42618401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2055: u = 7 + 2055*8 = 16447, B = 9473554, arrivals 193/85. -/
theorem cell2_arrivals :
    iter 193 9473554 = 1 ∧ iter 85 85261985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9473554 ↔ P 85261985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 9473554 = iter 192 85261985 := by
  decide +kernel
/-- Cell 3 at j = 2055: u = 11 + 2055*16 = 32891, B = 18945298, arrivals 86/129. -/
theorem cell3_arrivals :
    iter 86 18945298 = 1 ∧ iter 129 170507681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18945298 ↔ P 170507681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18945298 ≠ iter k 170507681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2055: u = 19 + 2055*32 = 65779, B = 37888786, arrivals 119/195. -/
theorem cell4_arrivals :
    iter 119 37888786 = 1 ∧ iter 195 340999073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37888786 ↔ P 340999073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 37888786 = iter 194 340999073 := by
  decide +kernel
/-- Cell 5 at j = 2055: u = 3 + 2055*64 = 131523, B = 75757330, arrivals 131/88. -/
theorem cell5_arrivals :
    iter 131 75757330 = 1 ∧ iter 88 681815969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75757330 ↔ P 681815969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75757330 ≠ iter k 681815969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2055: u = 99 + 2055*128 = 263139, B = 151568146, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 151568146 = 1 ∧ iter 89 1364113313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151568146 ↔ P 1364113313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 21605069. -/
theorem cell6_meet : iter 25 151568146 = iter 25 1364113313 := by
  decide +kernel
/-- Cell 7 at j = 2055: u = 35 + 2055*256 = 526115, B = 303042322, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 303042322 = 1 ∧ iter 152 2727380897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303042322 ↔ P 2727380897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 9599276. -/
theorem cell7_meet : iter 24 303042322 = iter 24 2727380897 := by
  decide +kernel
/-- Cell 8 at j = 2055: u = 419 + 2055*512 = 1052579, B = 606285586, arrivals 142/134. -/
theorem cell8_arrivals :
    iter 142 606285586 = 1 ∧ iter 134 5456570273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606285586 ↔ P 5456570273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 606285586 = iter 141 5456570273 := by
  decide +kernel
/-- Cell 9 at j = 2055: u = 675 + 2055*1024 = 2104995, B = 1212477202, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1212477202 = 1 ∧ iter 135 10912294817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212477202 ↔ P 10912294817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 5400965. -/
theorem cell9_meet : iter 30 1212477202 = iter 30 10912294817 := by
  decide +kernel
/-- Cell 10 at j = 2055: u = 163 + 2055*2048 = 4208803, B = 2424270610, arrivals 117/266. -/
theorem cell10_arrivals :
    iter 117 2424270610 = 1 ∧ iter 266 21818435489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2424270610 ↔ P 21818435489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2424270610 ≠ iter k 21818435489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2055: u = 1187 + 2055*4096 = 8418467, B = 4849037074, arrivals 156/118. -/
theorem cell11_arrivals :
    iter 156 4849037074 = 1 ∧ iter 118 43641333665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4849037074 ↔ P 43641333665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4849037074 = iter 155 43641333665 := by
  decide +kernel
/-- Cell 12 at j = 2055: u = 7331 + 2055*8192 = 16841891, B = 9700929298, arrivals 203/203. -/
theorem cell12_arrivals :
    iter 203 9700929298 = 1 ∧ iter 203 87308363681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9700929298 ↔ P 87308363681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 3650186. -/
theorem cell12_meet : iter 51 9700929298 = iter 51 87308363681 := by
  decide +kernel
/-- Cell 13 at j = 2055: u = 3235 + 2055*16384 = 33672355, B = 19395276562, arrivals 158/128. -/
theorem cell13_arrivals :
    iter 158 19395276562 = 1 ∧ iter 128 174557489057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19395276562 ↔ P 174557489057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 19395276562 = iter 157 174557489057 := by
  decide +kernel
/-- Cell 14 at j = 2055: u = 11427 + 2055*32768 = 67349667, B = 38793408274, arrivals 197/251. -/
theorem cell14_arrivals :
    iter 197 38793408274 = 1 ∧ iter 251 349140674465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38793408274 ↔ P 349140674465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 250, value 2. -/
theorem cell14_meet : iter 250 38793408274 = iter 250 349140674465 := by
  decide +kernel
/-- Cell 16 at j = 2055: u = 27811 + 2055*131072 = 269380771, B = 155163324178, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 155163324178 = 1 ∧ iter 123 1396469917601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155163324178 ↔ P 1396469917601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 48598103. -/
theorem cell16_meet : iter 37 155163324178 = iter 37 1396469917601 := by
  decide +kernel
/-- Cell 17 at j = 2055: u = 224419 + 2055*262144 = 538930339, B = 310423875346, arrivals 151/273. -/
theorem cell17_arrivals :
    iter 151 310423875346 = 1 ∧ iter 273 2793814878113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310423875346 ↔ P 2793814878113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 272, value 2. -/
theorem cell17_meet : iter 272 310423875346 = iter 272 2793814878113 := by
  decide +kernel
/-- Cell 18 at j = 2055: u = 93347 + 2055*524288 = 1077505187, B = 620642987794, arrivals 133/185. -/
theorem cell18_arrivals :
    iter 133 620642987794 = 1 ∧ iter 185 5585786890145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620642987794 ↔ P 5585786890145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 620642987794 = iter 184 5585786890145 := by
  decide +kernel
/-- Cell 28 at j = 2055: u = 409824419 + 2055*452984832 = 931293654179, B = 536425144807186, arrivals 214/241. -/
theorem cell28_arrivals :
    iter 214 536425144807186 = 1 ∧ iter 241 4827826303264673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536425144807186 ↔ P 4827826303264673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 536425144807186 ≠ iter k 4827826303264673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2055: [0, 1, 3, 5, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2367442 ≠ iter k 21306977 ∧
    iter k 4735378 ≠ iter k 42618401 ∧
    iter k 18945298 ≠ iter k 170507681 ∧
    iter k 75757330 ≠ iter k 681815969 ∧
    iter k 2424270610 ≠ iter k 21818435489 ∧
    iter k 536425144807186 ≠ iter k 4827826303264673 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2055
