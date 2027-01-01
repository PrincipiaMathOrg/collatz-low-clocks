set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2895.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2895, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2895 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2895.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2895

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










/-- Cell 0 at j = 2895: u = 0 + 2895*2 = 5790, B = 3335122, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 3335122 = 1 ∧ iter 79 30016097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3335122 ↔ P 30016097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 11. -/
theorem cell0_meet : iter 69 3335122 = iter 69 30016097 := by
  decide +kernel
/-- Cell 1 at j = 2895: u = 1 + 2895*4 = 11581, B = 6670738, arrivals 61/80. -/
theorem cell1_arrivals :
    iter 61 6670738 = 1 ∧ iter 80 60036641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6670738 ↔ P 60036641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6670738 ≠ iter k 60036641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2895: u = 7 + 2895*8 = 23167, B = 13344274, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 13344274 = 1 ∧ iter 100 120098465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13344274 ↔ P 120098465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 1902143. -/
theorem cell2_meet : iter 25 13344274 = iter 25 120098465 := by
  decide +kernel
/-- Cell 3 at j = 2895: u = 11 + 2895*16 = 46331, B = 26686738, arrivals 82/204. -/
theorem cell3_arrivals :
    iter 82 26686738 = 1 ∧ iter 204 240180641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26686738 ↔ P 240180641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 26686738 = iter 203 240180641 := by
  decide +kernel
/-- Cell 4 at j = 2895: u = 19 + 2895*32 = 92659, B = 53371666, arrivals 186/129. -/
theorem cell4_arrivals :
    iter 186 53371666 = 1 ∧ iter 129 480344993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53371666 ↔ P 480344993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53371666 ≠ iter k 480344993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2895: u = 3 + 2895*64 = 185283, B = 106723090, arrivals 187/114. -/
theorem cell5_arrivals :
    iter 187 106723090 = 1 ∧ iter 114 960507809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106723090 ↔ P 960507809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106723090 ≠ iter k 960507809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2895: u = 99 + 2895*128 = 370659, B = 213499666, arrivals 161/104. -/
theorem cell6_arrivals :
    iter 161 213499666 = 1 ∧ iter 104 1921496993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213499666 ↔ P 1921496993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 213499666 ≠ iter k 1921496993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2895: u = 35 + 2895*256 = 741155, B = 426905362, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 426905362 = 1 ∧ iter 216 3842148257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426905362 ↔ P 3842148257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 96162167. -/
theorem cell7_meet : iter 18 426905362 = iter 18 3842148257 := by
  decide +kernel
/-- Cell 8 at j = 2895: u = 419 + 2895*512 = 1482659, B = 854011666, arrivals 198/198. -/
theorem cell8_arrivals :
    iter 198 854011666 = 1 ∧ iter 198 7686104993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854011666 ↔ P 7686104993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 732881. -/
theorem cell8_meet : iter 72 854011666 = iter 72 7686104993 := by
  decide +kernel
/-- Cell 9 at j = 2895: u = 675 + 2895*1024 = 2965155, B = 1707929362, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1707929362 = 1 ∧ iter 191 15371364257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1707929362 ↔ P 15371364257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 20287865. -/
theorem cell9_meet : iter 27 1707929362 = iter 27 15371364257 := by
  decide +kernel
/-- Cell 10 at j = 2895: u = 163 + 2895*2048 = 5929123, B = 3415174930, arrivals 89/165. -/
theorem cell10_arrivals :
    iter 89 3415174930 = 1 ∧ iter 165 30736574369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3415174930 ↔ P 30736574369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3415174930 = iter 164 30736574369 := by
  decide +kernel
/-- Cell 11 at j = 2895: u = 1187 + 2895*4096 = 11859107, B = 6830845714, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6830845714 = 1 ∧ iter 166 61477611425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6830845714 ↔ P 61477611425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 77, value 183188. -/
theorem cell11_meet : iter 77 6830845714 = iter 77 61477611425 := by
  decide +kernel
/-- Cell 12 at j = 2895: u = 7331 + 2895*8192 = 23723171, B = 13664546578, arrivals 105/202. -/
theorem cell12_arrivals :
    iter 105 13664546578 = 1 ∧ iter 202 122980919201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13664546578 ↔ P 122980919201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13664546578 ≠ iter k 122980919201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2895: u = 3235 + 2895*16384 = 47434915, B = 27322511122, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 27322511122 = 1 ∧ iter 176 245902600097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27322511122 ↔ P 245902600097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 33500. -/
theorem cell13_meet : iter 129 27322511122 = iter 129 245902600097 := by
  decide +kernel
/-- Cell 14 at j = 2895: u = 11427 + 2895*32768 = 94874787, B = 54647877394, arrivals 242/158. -/
theorem cell14_arrivals :
    iter 242 54647877394 = 1 ∧ iter 158 491830896545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54647877394 ↔ P 491830896545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 54647877394 = iter 241 491830896545 := by
  decide +kernel
/-- Cell 16 at j = 2895: u = 27811 + 2895*131072 = 379481251, B = 218581200658, arrivals 179/125. -/
theorem cell16_arrivals :
    iter 179 218581200658 = 1 ∧ iter 125 1967230805921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218581200658 ↔ P 1967230805921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 218581200658 = iter 178 1967230805921 := by
  decide +kernel
/-- Cell 17 at j = 2895: u = 224419 + 2895*262144 = 759131299, B = 437259628306, arrivals 110/180. -/
theorem cell17_arrivals :
    iter 110 437259628306 = 1 ∧ iter 180 3935336654753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437259628306 ↔ P 3935336654753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 437259628306 = iter 179 3935336654753 := by
  decide +kernel
/-- Cell 18 at j = 2895: u = 93347 + 2895*524288 = 1517907107, B = 874314493714, arrivals 111/143. -/
theorem cell18_arrivals :
    iter 111 874314493714 = 1 ∧ iter 143 7868830443425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874314493714 ↔ P 7868830443425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 874314493714 = iter 142 7868830443425 := by
  decide +kernel
/-- Cell 28 at j = 2895: u = 409824419 + 2895*452984832 = 1311800913059, B = 755597325922066, arrivals 178/373. -/
theorem cell28_arrivals :
    iter 178 755597325922066 = 1 ∧ iter 373 6800375933298593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755597325922066 ↔ P 6800375933298593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 755597325922066 ≠ iter k 6800375933298593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2895: [1, 4, 5, 6, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6670738 ≠ iter k 60036641 ∧
    iter k 53371666 ≠ iter k 480344993 ∧
    iter k 106723090 ≠ iter k 960507809 ∧
    iter k 213499666 ≠ iter k 1921496993 ∧
    iter k 13664546578 ≠ iter k 122980919201 ∧
    iter k 755597325922066 ≠ iter k 6800375933298593 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2895
