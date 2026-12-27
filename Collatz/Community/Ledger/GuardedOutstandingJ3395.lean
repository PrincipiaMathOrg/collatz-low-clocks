set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3395.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3395, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3395 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3395.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3395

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










/-- Cell 0 at j = 3395: u = 0 + 3395*2 = 6790, B = 3911122, arrivals 206/130. -/
theorem cell0_arrivals :
    iter 206 3911122 = 1 ∧ iter 130 35200097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3911122 ↔ P 35200097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3911122 = iter 205 35200097 := by
  decide +kernel
/-- Cell 1 at j = 3395: u = 1 + 3395*4 = 13581, B = 7822738, arrivals 131/96. -/
theorem cell1_arrivals :
    iter 131 7822738 = 1 ∧ iter 96 70404641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7822738 ↔ P 70404641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7822738 ≠ iter k 70404641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3395: u = 7 + 3395*8 = 27167, B = 15648274, arrivals 105/86. -/
theorem cell2_arrivals :
    iter 105 15648274 = 1 ∧ iter 86 140834465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15648274 ↔ P 140834465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15648274 ≠ iter k 140834465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3395: u = 11 + 3395*16 = 54331, B = 31294738, arrivals 163/193. -/
theorem cell3_arrivals :
    iter 163 31294738 = 1 ∧ iter 193 281652641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31294738 ↔ P 281652641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 192, value 2. -/
theorem cell3_meet : iter 192 31294738 = iter 192 281652641 := by
  decide +kernel
/-- Cell 4 at j = 3395: u = 19 + 3395*32 = 108659, B = 62587666, arrivals 134/72. -/
theorem cell4_arrivals :
    iter 134 62587666 = 1 ∧ iter 72 563288993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62587666 ↔ P 563288993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 62587666 = iter 133 563288993 := by
  decide +kernel
/-- Cell 5 at j = 3395: u = 3 + 3395*64 = 217283, B = 125155090, arrivals 211/138. -/
theorem cell5_arrivals :
    iter 211 125155090 = 1 ∧ iter 138 1126395809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125155090 ↔ P 1126395809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125155090 ≠ iter k 1126395809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3395: u = 99 + 3395*128 = 434659, B = 250363666, arrivals 136/155. -/
theorem cell6_arrivals :
    iter 136 250363666 = 1 ∧ iter 155 2253272993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250363666 ↔ P 2253272993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250363666 ≠ iter k 2253272993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3395: u = 35 + 3395*256 = 869155, B = 500633362, arrivals 213/75. -/
theorem cell7_arrivals :
    iter 213 500633362 = 1 ∧ iter 75 4505700257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500633362 ↔ P 4505700257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 212, value 2. -/
theorem cell7_meet : iter 212 500633362 = iter 212 4505700257 := by
  decide +kernel
/-- Cell 8 at j = 3395: u = 419 + 3395*512 = 1738659, B = 1001467666, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1001467666 = 1 ∧ iter 138 9013208993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001467666 ↔ P 9013208993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 77, value 26858. -/
theorem cell8_meet : iter 77 1001467666 = iter 77 9013208993 := by
  decide +kernel
/-- Cell 9 at j = 3395: u = 675 + 3395*1024 = 3477155, B = 2002841362, arrivals 139/142. -/
theorem cell9_arrivals :
    iter 139 2002841362 = 1 ∧ iter 142 18025572257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2002841362 ↔ P 18025572257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2002841362 ≠ iter k 18025572257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3395: u = 163 + 3395*2048 = 6953123, B = 4004998930, arrivals 140/151. -/
theorem cell10_arrivals :
    iter 140 4004998930 = 1 ∧ iter 151 36044990369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4004998930 ↔ P 36044990369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4004998930 ≠ iter k 36044990369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3395: u = 1187 + 3395*4096 = 13907107, B = 8010493714, arrivals 144/160. -/
theorem cell11_arrivals :
    iter 144 8010493714 = 1 ∧ iter 160 72094443425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8010493714 ↔ P 72094443425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8010493714 = iter 159 72094443425 := by
  decide +kernel
/-- Cell 12 at j = 3395: u = 7331 + 3395*8192 = 27819171, B = 16023842578, arrivals 145/145. -/
theorem cell12_arrivals :
    iter 145 16023842578 = 1 ∧ iter 145 144214583201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16023842578 ↔ P 144214583201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 3014660. -/
theorem cell12_meet : iter 52 16023842578 = iter 52 144214583201 := by
  decide +kernel
/-- Cell 13 at j = 3395: u = 3235 + 3395*16384 = 55626915, B = 32041103122, arrivals 203/146. -/
theorem cell13_arrivals :
    iter 203 32041103122 = 1 ∧ iter 146 288369928097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32041103122 ↔ P 288369928097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32041103122 ≠ iter k 288369928097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3395: u = 11427 + 3395*32768 = 111258787, B = 64085061394, arrivals 212/182. -/
theorem cell14_arrivals :
    iter 212 64085061394 = 1 ∧ iter 182 576765552545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64085061394 ↔ P 576765552545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 64085061394 = iter 211 576765552545 := by
  decide +kernel
/-- Cell 16 at j = 3395: u = 27811 + 3395*131072 = 445017251, B = 256329936658, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 256329936658 = 1 ∧ iter 176 2306969429921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256329936658 ↔ P 2306969429921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 715250. -/
theorem cell16_meet : iter 66 256329936658 = iter 66 2306969429921 := by
  decide +kernel
/-- Cell 17 at j = 3395: u = 224419 + 3395*262144 = 890203299, B = 512757100306, arrivals 215/150. -/
theorem cell17_arrivals :
    iter 215 512757100306 = 1 ∧ iter 150 4614813902753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512757100306 ↔ P 4614813902753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 512757100306 ≠ iter k 4614813902753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3395: u = 93347 + 3395*524288 = 1780051107, B = 1025309437714, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 1025309437714 = 1 ∧ iter 208 9227784939425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025309437714 ↔ P 9227784939425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 93116. -/
theorem cell18_meet : iter 128 1025309437714 = iter 128 9227784939425 := by
  decide +kernel
/-- Cell 28 at j = 3395: u = 409824419 + 3395*452984832 = 1538293329059, B = 886056957538066, arrivals 156/221. -/
theorem cell28_arrivals :
    iter 156 886056957538066 = 1 ∧ iter 221 7974512617842593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886056957538066 ↔ P 7974512617842593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 886056957538066 ≠ iter k 7974512617842593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3395: [1, 2, 5, 6, 9, 10, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7822738 ≠ iter k 70404641 ∧
    iter k 15648274 ≠ iter k 140834465 ∧
    iter k 125155090 ≠ iter k 1126395809 ∧
    iter k 250363666 ≠ iter k 2253272993 ∧
    iter k 2002841362 ≠ iter k 18025572257 ∧
    iter k 4004998930 ≠ iter k 36044990369 ∧
    iter k 32041103122 ≠ iter k 288369928097 ∧
    iter k 512757100306 ≠ iter k 4614813902753 ∧
    iter k 886056957538066 ≠ iter k 7974512617842593 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3395
