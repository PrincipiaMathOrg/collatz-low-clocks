set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3167.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3167, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3167 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3167.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3167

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










/-- Cell 0 at j = 3167: u = 0 + 3167*2 = 6334, B = 3648466, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3648466 = 1 ∧ iter 87 32836193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3648466 ↔ P 32836193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 58574. -/
theorem cell0_meet : iter 44 3648466 = iter 44 32836193 := by
  decide +kernel
/-- Cell 1 at j = 3167: u = 1 + 3167*4 = 12669, B = 7297426, arrivals 129/45. -/
theorem cell1_arrivals :
    iter 129 7297426 = 1 ∧ iter 45 65676833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7297426 ↔ P 65676833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 7297426 = iter 128 65676833 := by
  decide +kernel
/-- Cell 2 at j = 3167: u = 7 + 3167*8 = 25343, B = 14597650, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14597650 = 1 ∧ iter 135 131378849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14597650 ↔ P 131378849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 520202. -/
theorem cell2_meet : iter 27 14597650 = iter 27 131378849 := by
  decide +kernel
/-- Cell 3 at j = 3167: u = 11 + 3167*16 = 50683, B = 29193490, arrivals 71/155. -/
theorem cell3_arrivals :
    iter 71 29193490 = 1 ∧ iter 155 262741409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29193490 ↔ P 262741409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 29193490 = iter 154 262741409 := by
  decide +kernel
/-- Cell 4 at j = 3167: u = 19 + 3167*32 = 101363, B = 58385170, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58385170 = 1 ∧ iter 156 525466529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58385170 ↔ P 525466529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 21971. -/
theorem cell4_meet : iter 51 58385170 = iter 51 525466529 := by
  decide +kernel
/-- Cell 5 at j = 3167: u = 3 + 3167*64 = 202691, B = 116750098, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 116750098 = 1 ∧ iter 149 1050750881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116750098 ↔ P 1050750881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 4160495. -/
theorem cell5_meet : iter 27 116750098 = iter 27 1050750881 := by
  decide +kernel
/-- Cell 6 at j = 3167: u = 99 + 3167*128 = 405475, B = 233553682, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 233553682 = 1 ∧ iter 120 2101983137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233553682 ↔ P 2101983137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 3699065. -/
theorem cell6_meet : iter 25 233553682 = iter 25 2101983137 := by
  decide +kernel
/-- Cell 7 at j = 3167: u = 35 + 3167*256 = 810787, B = 467013394, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 467013394 = 1 ∧ iter 94 4203120545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467013394 ↔ P 4203120545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 105196664. -/
theorem cell7_meet : iter 18 467013394 = iter 18 4203120545 := by
  decide +kernel
/-- Cell 8 at j = 3167: u = 419 + 3167*512 = 1621923, B = 934227730, arrivals 95/136. -/
theorem cell8_arrivals :
    iter 95 934227730 = 1 ∧ iter 136 8408049569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934227730 ↔ P 8408049569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 934227730 ≠ iter k 8408049569 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3167: u = 675 + 3167*1024 = 3243683, B = 1868361490, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1868361490 = 1 ∧ iter 153 16815253409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1868361490 ↔ P 16815253409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 9524. -/
theorem cell9_meet : iter 100 1868361490 = iter 100 16815253409 := by
  decide +kernel
/-- Cell 10 at j = 3167: u = 163 + 3167*2048 = 6486179, B = 3736039186, arrivals 86/127. -/
theorem cell10_arrivals :
    iter 86 3736039186 = 1 ∧ iter 127 33624352673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3736039186 ↔ P 33624352673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3736039186 ≠ iter k 33624352673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3167: u = 1187 + 3167*4096 = 12973219, B = 7472574226, arrivals 144/255. -/
theorem cell11_arrivals :
    iter 144 7472574226 = 1 ∧ iter 255 67253168033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7472574226 ↔ P 67253168033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7472574226 ≠ iter k 67253168033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3167: u = 7331 + 3167*8192 = 25951395, B = 14948003602, arrivals 229/256. -/
theorem cell12_arrivals :
    iter 229 14948003602 = 1 ∧ iter 256 134532032417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14948003602 ↔ P 134532032417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14948003602 ≠ iter k 134532032417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3167: u = 3235 + 3167*16384 = 51891363, B = 29889425170, arrivals 230/92. -/
theorem cell13_arrivals :
    iter 230 29889425170 = 1 ∧ iter 92 269004826529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29889425170 ↔ P 269004826529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 29889425170 = iter 229 269004826529 := by
  decide +kernel
/-- Cell 14 at j = 3167: u = 11427 + 3167*32768 = 103787683, B = 59781705490, arrivals 231/258. -/
theorem cell14_arrivals :
    iter 231 59781705490 = 1 ∧ iter 258 538035349409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59781705490 ↔ P 538035349409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59781705490 ≠ iter k 538035349409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3167: u = 27811 + 3167*131072 = 415132835, B = 239116513042, arrivals 133/298. -/
theorem cell16_arrivals :
    iter 133 239116513042 = 1 ∧ iter 298 2152048617377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239116513042 ↔ P 2152048617377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 239116513042 ≠ iter k 2152048617377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3167: u = 224419 + 3167*262144 = 830434467, B = 478330253074, arrivals 169/215. -/
theorem cell17_arrivals :
    iter 169 478330253074 = 1 ∧ iter 215 4304972277665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478330253074 ↔ P 4304972277665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 478330253074 = iter 214 4304972277665 := by
  decide +kernel
/-- Cell 18 at j = 3167: u = 93347 + 3167*524288 = 1660513443, B = 956455743250, arrivals 105/262. -/
theorem cell18_arrivals :
    iter 105 956455743250 = 1 ∧ iter 262 8608101689249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956455743250 ↔ P 8608101689249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 956455743250 ≠ iter k 8608101689249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3167: u = 409824419 + 3167*452984832 = 1435012787363, B = 826567365521170, arrivals 140/335. -/
theorem cell28_arrivals :
    iter 140 826567365521170 = 1 ∧ iter 335 7439106289690529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826567365521170 ↔ P 7439106289690529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 826567365521170 ≠ iter k 7439106289690529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3167: [8, 10, 11, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 934227730 ≠ iter k 8408049569 ∧
    iter k 3736039186 ≠ iter k 33624352673 ∧
    iter k 7472574226 ≠ iter k 67253168033 ∧
    iter k 14948003602 ≠ iter k 134532032417 ∧
    iter k 59781705490 ≠ iter k 538035349409 ∧
    iter k 239116513042 ≠ iter k 2152048617377 ∧
    iter k 956455743250 ≠ iter k 8608101689249 ∧
    iter k 826567365521170 ≠ iter k 7439106289690529 :=
  ⟨cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3167
