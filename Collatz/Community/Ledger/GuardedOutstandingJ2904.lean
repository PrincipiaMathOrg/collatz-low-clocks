set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2904.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2904, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2904 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2904.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2904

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










/-- Cell 0 at j = 2904: u = 0 + 2904*2 = 5808, B = 3345490, arrivals 136/136. -/
theorem cell0_arrivals :
    iter 136 3345490 = 1 ∧ iter 136 30109409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3345490 ↔ P 30109409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 158960. -/
theorem cell0_meet : iter 25 3345490 = iter 25 30109409 := by
  decide +kernel
/-- Cell 1 at j = 2904: u = 1 + 2904*4 = 11617, B = 6691474, arrivals 107/45. -/
theorem cell1_arrivals :
    iter 107 6691474 = 1 ∧ iter 45 60223265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6691474 ↔ P 60223265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 6691474 = iter 106 60223265 := by
  decide +kernel
/-- Cell 2 at j = 2904: u = 7 + 2904*8 = 23239, B = 13385746, arrivals 92/111. -/
theorem cell2_arrivals :
    iter 92 13385746 = 1 ∧ iter 111 120471713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13385746 ↔ P 120471713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13385746 ≠ iter k 120471713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2904: u = 11 + 2904*16 = 46475, B = 26769682, arrivals 120/128. -/
theorem cell3_arrivals :
    iter 120 26769682 = 1 ∧ iter 128 240927137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26769682 ↔ P 240927137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 26769682 = iter 127 240927137 := by
  decide +kernel
/-- Cell 4 at j = 2904: u = 19 + 2904*32 = 92947, B = 53537554, arrivals 140/67. -/
theorem cell4_arrivals :
    iter 140 53537554 = 1 ∧ iter 67 481837985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53537554 ↔ P 481837985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53537554 ≠ iter k 481837985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2904: u = 3 + 2904*64 = 185859, B = 107054866, arrivals 114/179. -/
theorem cell5_arrivals :
    iter 114 107054866 = 1 ∧ iter 179 963493793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107054866 ↔ P 963493793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107054866 ≠ iter k 963493793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2904: u = 99 + 2904*128 = 371811, B = 214163218, arrivals 115/69. -/
theorem cell6_arrivals :
    iter 115 214163218 = 1 ∧ iter 69 1927468961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214163218 ↔ P 1927468961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 214163218 = iter 114 1927468961 := by
  decide +kernel
/-- Cell 7 at j = 2904: u = 35 + 2904*256 = 743459, B = 428232466, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 428232466 = 1 ∧ iter 143 3854092193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428232466 ↔ P 3854092193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42871601. -/
theorem cell7_meet : iter 16 428232466 = iter 16 3854092193 := by
  decide +kernel
/-- Cell 8 at j = 2904: u = 419 + 2904*512 = 1487267, B = 856665874, arrivals 228/228. -/
theorem cell8_arrivals :
    iter 228 856665874 = 1 ∧ iter 228 7709992865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856665874 ↔ P 7709992865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 64322489. -/
theorem cell8_meet : iter 18 856665874 = iter 18 7709992865 := by
  decide +kernel
/-- Cell 9 at j = 2904: u = 675 + 2904*1024 = 2974371, B = 1713237778, arrivals 118/191. -/
theorem cell9_arrivals :
    iter 118 1713237778 = 1 ∧ iter 191 15419140001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1713237778 ↔ P 15419140001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1713237778 ≠ iter k 15419140001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2904: u = 163 + 2904*2048 = 5947555, B = 3425791762, arrivals 119/184. -/
theorem cell10_arrivals :
    iter 119 3425791762 = 1 ∧ iter 184 30832125857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3425791762 ↔ P 30832125857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3425791762 ≠ iter k 30832125857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2904: u = 1187 + 2904*4096 = 11895971, B = 6852079378, arrivals 117/147. -/
theorem cell11_arrivals :
    iter 117 6852079378 = 1 ∧ iter 147 61668714401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6852079378 ↔ P 61668714401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 6852079378 = iter 146 61668714401 := by
  decide +kernel
/-- Cell 12 at j = 2904: u = 7331 + 2904*8192 = 23796899, B = 13707013906, arrivals 137/148. -/
theorem cell12_arrivals :
    iter 137 13707013906 = 1 ∧ iter 148 123363125153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13707013906 ↔ P 123363125153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13707013906 ≠ iter k 123363125153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2904: u = 3235 + 2904*16384 = 47582371, B = 27407445778, arrivals 214/233. -/
theorem cell13_arrivals :
    iter 214 27407445778 = 1 ∧ iter 233 246667012001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27407445778 ↔ P 246667012001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27407445778 ≠ iter k 246667012001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2904: u = 11427 + 2904*32768 = 95169699, B = 54817746706, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 54817746706 = 1 ∧ iter 139 493359720353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54817746706 ↔ P 493359720353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 57946232. -/
theorem cell14_meet : iter 40 54817746706 = iter 40 493359720353 := by
  decide +kernel
/-- Cell 16 at j = 2904: u = 27811 + 2904*131072 = 380660899, B = 219260677906, arrivals 160/182. -/
theorem cell16_arrivals :
    iter 160 219260677906 = 1 ∧ iter 182 1973346101153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219260677906 ↔ P 1973346101153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 219260677906 = iter 181 1973346101153 := by
  decide +kernel
/-- Cell 17 at j = 2904: u = 224419 + 2904*262144 = 761490595, B = 438618582802, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 438618582802 = 1 ∧ iter 142 3947567245217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438618582802 ↔ P 3947567245217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 305975. -/
theorem cell17_meet : iter 68 438618582802 = iter 68 3947567245217 := by
  decide +kernel
/-- Cell 18 at j = 2904: u = 93347 + 2904*524288 = 1522625699, B = 877032402706, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 877032402706 = 1 ∧ iter 154 7893291624353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877032402706 ↔ P 7893291624353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 2037053. -/
theorem cell18_meet : iter 52 877032402706 = iter 52 7893291624353 := by
  decide +kernel
/-- Cell 28 at j = 2904: u = 409824419 + 2904*452984832 = 1315877776547, B = 757945599291154, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 757945599291154 = 1 ∧ iter 186 6821510393620385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757945599291154 ↔ P 6821510393620385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 178044898781. -/
theorem cell28_meet : iter 39 757945599291154 = iter 39 6821510393620385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2904: [2, 4, 5, 9, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13385746 ≠ iter k 120471713 ∧
    iter k 53537554 ≠ iter k 481837985 ∧
    iter k 107054866 ≠ iter k 963493793 ∧
    iter k 1713237778 ≠ iter k 15419140001 ∧
    iter k 3425791762 ≠ iter k 30832125857 ∧
    iter k 13707013906 ≠ iter k 123363125153 ∧
    iter k 27407445778 ≠ iter k 246667012001 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2904
