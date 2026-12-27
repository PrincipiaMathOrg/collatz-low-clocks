set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1318.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1318, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1318 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1318.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1318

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










/-- Cell 0 at j = 1318: u = 0 + 1318*2 = 2636, B = 1518418, arrivals 141/138. -/
theorem cell0_arrivals :
    iter 141 1518418 = 1 ∧ iter 138 13665761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1518418 ↔ P 13665761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1518418 ≠ iter k 13665761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1318: u = 1 + 1318*4 = 5273, B = 3037330, arrivals 120/90. -/
theorem cell1_arrivals :
    iter 120 3037330 = 1 ∧ iter 90 27335969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3037330 ↔ P 27335969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 3037330 = iter 119 27335969 := by
  decide +kernel
/-- Cell 2 at j = 1318: u = 7 + 1318*8 = 10551, B = 6077458, arrivals 121/94. -/
theorem cell2_arrivals :
    iter 121 6077458 = 1 ∧ iter 94 54697121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6077458 ↔ P 54697121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6077458 ≠ iter k 54697121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1318: u = 11 + 1318*16 = 21099, B = 12153106, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 12153106 = 1 ∧ iter 130 109377953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12153106 ↔ P 109377953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 8930. -/
theorem cell3_meet : iter 96 12153106 = iter 96 109377953 := by
  decide +kernel
/-- Cell 4 at j = 1318: u = 19 + 1318*32 = 42195, B = 24304402, arrivals 150/77. -/
theorem cell4_arrivals :
    iter 150 24304402 = 1 ∧ iter 77 218739617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24304402 ↔ P 218739617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24304402 ≠ iter k 218739617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1318: u = 3 + 1318*64 = 84355, B = 48588562, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 48588562 = 1 ∧ iter 113 437297057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48588562 ↔ P 437297057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 4104290. -/
theorem cell5_meet : iter 21 48588562 = iter 21 437297057 := by
  decide +kernel
/-- Cell 6 at j = 1318: u = 99 + 1318*128 = 168803, B = 97230610, arrivals 114/133. -/
theorem cell6_arrivals :
    iter 114 97230610 = 1 ∧ iter 133 875075489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97230610 ↔ P 875075489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 97230610 ≠ iter k 875075489 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1318: u = 35 + 1318*256 = 337443, B = 194367250, arrivals 99/134. -/
theorem cell7_arrivals :
    iter 99 194367250 = 1 ∧ iter 134 1749305249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194367250 ↔ P 1749305249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 194367250 ≠ iter k 1749305249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1318: u = 419 + 1318*512 = 675235, B = 388935442, arrivals 238/135. -/
theorem cell8_arrivals :
    iter 238 388935442 = 1 ∧ iter 135 3500418977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388935442 ↔ P 3500418977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 388935442 ≠ iter k 3500418977 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1318: u = 675 + 1318*1024 = 1350307, B = 777776914, arrivals 98/239. -/
theorem cell9_arrivals :
    iter 98 777776914 = 1 ∧ iter 239 6999992225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777776914 ↔ P 6999992225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 777776914 ≠ iter k 6999992225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1318: u = 163 + 1318*2048 = 2699427, B = 1554870034, arrivals 118/167. -/
theorem cell10_arrivals :
    iter 118 1554870034 = 1 ∧ iter 167 13993830305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1554870034 ↔ P 13993830305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1554870034 ≠ iter k 13993830305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1318: u = 1187 + 1318*4096 = 5399715, B = 3110235922, arrivals 141/119. -/
theorem cell11_arrivals :
    iter 141 3110235922 = 1 ∧ iter 119 27992123297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3110235922 ↔ P 27992123297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 3110235922 = iter 140 27992123297 := by
  decide +kernel
/-- Cell 12 at j = 1318: u = 7331 + 1318*8192 = 10804387, B = 6223326994, arrivals 139/104. -/
theorem cell12_arrivals :
    iter 139 6223326994 = 1 ∧ iter 104 56009942945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6223326994 ↔ P 56009942945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6223326994 ≠ iter k 56009942945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1318: u = 3235 + 1318*16384 = 21597347, B = 12440071954, arrivals 154/113. -/
theorem cell13_arrivals :
    iter 154 12440071954 = 1 ∧ iter 113 111960647585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12440071954 ↔ P 111960647585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12440071954 ≠ iter k 111960647585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1318: u = 11427 + 1318*32768 = 43199651, B = 24882999058, arrivals 179/144. -/
theorem cell14_arrivals :
    iter 179 24882999058 = 1 ∧ iter 144 223946991521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24882999058 ↔ P 223946991521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24882999058 ≠ iter k 223946991521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1318: u = 27811 + 1318*131072 = 172780707, B = 99521687314, arrivals 116/154. -/
theorem cell16_arrivals :
    iter 116 99521687314 = 1 ∧ iter 154 895695185825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99521687314 ↔ P 895695185825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 99521687314 = iter 153 895695185825 := by
  decide +kernel
/-- Cell 17 at j = 1318: u = 224419 + 1318*262144 = 345730211, B = 199140601618, arrivals 109/174. -/
theorem cell17_arrivals :
    iter 109 199140601618 = 1 ∧ iter 174 1792265414561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199140601618 ↔ P 1792265414561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 199140601618 ≠ iter k 1792265414561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1318: u = 93347 + 1318*524288 = 691104931, B = 398076440338, arrivals 107/110. -/
theorem cell18_arrivals :
    iter 107 398076440338 = 1 ∧ iter 110 3582687963041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398076440338 ↔ P 3582687963041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 398076440338 ≠ iter k 3582687963041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1318: u = 409824419 + 1318*452984832 = 597443832995, B = 344127647805202, arrivals 164/234. -/
theorem cell28_arrivals :
    iter 164 344127647805202 = 1 ∧ iter 234 3097148830246817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344127647805202 ↔ P 3097148830246817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 344127647805202 = iter 233 3097148830246817 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 1318: [0, 2, 4, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1518418 ≠ iter k 13665761 ∧
    iter k 6077458 ≠ iter k 54697121 ∧
    iter k 24304402 ≠ iter k 218739617 ∧
    iter k 97230610 ≠ iter k 875075489 ∧
    iter k 194367250 ≠ iter k 1749305249 ∧
    iter k 388935442 ≠ iter k 3500418977 ∧
    iter k 777776914 ≠ iter k 6999992225 ∧
    iter k 1554870034 ≠ iter k 13993830305 ∧
    iter k 6223326994 ≠ iter k 56009942945 ∧
    iter k 12440071954 ≠ iter k 111960647585 ∧
    iter k 24882999058 ≠ iter k 223946991521 ∧
    iter k 199140601618 ≠ iter k 1792265414561 ∧
    iter k 398076440338 ≠ iter k 3582687963041 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1318
