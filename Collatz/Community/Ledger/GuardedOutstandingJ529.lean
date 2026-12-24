set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 529.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 529, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 529 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 529.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ529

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










/-- Cell 0 at j = 529: u = 0 + 529*2 = 1058, B = 609490, arrivals 75/113. -/
theorem cell0_arrivals :
    iter 75 609490 = 1 ∧ iter 113 5485409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609490 ↔ P 5485409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 609490 = iter 112 5485409 := by
  decide +kernel
/-- Cell 1 at j = 529: u = 1 + 529*4 = 2117, B = 1219474, arrivals 95/95. -/
theorem cell1_arrivals :
    iter 95 1219474 = 1 ∧ iter 95 10975265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219474 ↔ P 10975265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 6527. -/
theorem cell1_meet : iter 44 1219474 = iter 44 10975265 := by
  decide +kernel
/-- Cell 2 at j = 529: u = 7 + 529*8 = 4239, B = 2441746, arrivals 45/115. -/
theorem cell2_arrivals :
    iter 45 2441746 = 1 ∧ iter 115 21975713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2441746 ↔ P 21975713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 2441746 = iter 114 21975713 := by
  decide +kernel
/-- Cell 3 at j = 529: u = 11 + 529*16 = 8475, B = 4881682, arrivals 219/143. -/
theorem cell3_arrivals :
    iter 219 4881682 = 1 ∧ iter 143 43935137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4881682 ↔ P 43935137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 218, value 2. -/
theorem cell3_meet : iter 218 4881682 = iter 218 43935137 := by
  decide +kernel
/-- Cell 4 at j = 529: u = 19 + 529*32 = 16947, B = 9761554, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 9761554 = 1 ∧ iter 136 87853985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9761554 ↔ P 87853985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 13061. -/
theorem cell4_meet : iter 46 9761554 = iter 46 87853985 := by
  decide +kernel
/-- Cell 5 at j = 529: u = 3 + 529*64 = 33859, B = 19502866, arrivals 118/64. -/
theorem cell5_arrivals :
    iter 118 19502866 = 1 ∧ iter 64 175525793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19502866 ↔ P 175525793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 19502866 = iter 117 175525793 := by
  decide +kernel
/-- Cell 6 at j = 529: u = 99 + 529*128 = 67811, B = 39059218, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 39059218 = 1 ∧ iter 138 351532961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39059218 ↔ P 351532961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 47. -/
theorem cell6_meet : iter 72 39059218 = iter 72 351532961 := by
  decide +kernel
/-- Cell 7 at j = 529: u = 35 + 529*256 = 135459, B = 78024466, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 78024466 = 1 ∧ iter 166 702220193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78024466 ↔ P 702220193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 11716886. -/
theorem cell7_meet : iter 17 78024466 = iter 17 702220193 := by
  decide +kernel
/-- Cell 8 at j = 529: u = 419 + 529*512 = 271267, B = 156249874, arrivals 83/167. -/
theorem cell8_arrivals :
    iter 83 156249874 = 1 ∧ iter 167 1406248865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156249874 ↔ P 1406248865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 166, value 2. -/
theorem cell8_meet : iter 166 156249874 = iter 166 1406248865 := by
  decide +kernel
/-- Cell 9 at j = 529: u = 675 + 529*1024 = 542371, B = 312405778, arrivals 122/168. -/
theorem cell9_arrivals :
    iter 122 312405778 = 1 ∧ iter 168 2811652001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312405778 ↔ P 2811652001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 312405778 = iter 167 2811652001 := by
  decide +kernel
/-- Cell 10 at j = 529: u = 163 + 529*2048 = 1083555, B = 624127762, arrivals 180/123. -/
theorem cell10_arrivals :
    iter 180 624127762 = 1 ∧ iter 123 5617149857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624127762 ↔ P 5617149857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 624127762 ≠ iter k 5617149857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 529: u = 1187 + 529*4096 = 2167971, B = 1248751378, arrivals 105/151. -/
theorem cell11_arrivals :
    iter 105 1248751378 = 1 ∧ iter 151 11238762401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248751378 ↔ P 11238762401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 1248751378 = iter 150 11238762401 := by
  decide +kernel
/-- Cell 12 at j = 529: u = 7331 + 529*8192 = 4340899, B = 2500357906, arrivals 155/182. -/
theorem cell12_arrivals :
    iter 155 2500357906 = 1 ∧ iter 182 22503221153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2500357906 ↔ P 22503221153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2500357906 ≠ iter k 22503221153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 529: u = 3235 + 529*16384 = 8670371, B = 4994133778, arrivals 164/183. -/
theorem cell13_arrivals :
    iter 164 4994133778 = 1 ∧ iter 183 44947204001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4994133778 ↔ P 44947204001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4994133778 ≠ iter k 44947204001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 529: u = 11427 + 529*32768 = 17345699, B = 9991122706, arrivals 165/192. -/
theorem cell14_arrivals :
    iter 165 9991122706 = 1 ∧ iter 192 89920104353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9991122706 ↔ P 89920104353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9991122706 ≠ iter k 89920104353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 529: u = 27811 + 529*131072 = 69364899, B = 39954181906, arrivals 129/186. -/
theorem cell16_arrivals :
    iter 129 39954181906 = 1 ∧ iter 186 359587637153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39954181906 ↔ P 359587637153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39954181906 ≠ iter k 359587637153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 529: u = 224419 + 529*262144 = 138898595, B = 80005590802, arrivals 92/160. -/
theorem cell17_arrivals :
    iter 92 80005590802 = 1 ∧ iter 160 720050317217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80005590802 ↔ P 720050317217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 80005590802 = iter 159 720050317217 := by
  decide +kernel
/-- Cell 18 at j = 529: u = 93347 + 529*524288 = 277441699, B = 159806418706, arrivals 169/145. -/
theorem cell18_arrivals :
    iter 169 159806418706 = 1 ∧ iter 145 1438257768353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159806418706 ↔ P 1438257768353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 159806418706 = iter 168 1438257768353 := by
  decide +kernel
/-- Cell 28 at j = 529: u = 409824419 + 529*452984832 = 240038800547, B = 138262349115154, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 138262349115154 = 1 ∧ iter 212 1244361142036385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138262349115154 ↔ P 1244361142036385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 9134566922. -/
theorem cell28_meet : iter 44 138262349115154 = iter 44 1244361142036385 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 529: [10, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 624127762 ≠ iter k 5617149857 ∧
    iter k 2500357906 ≠ iter k 22503221153 ∧
    iter k 4994133778 ≠ iter k 44947204001 ∧
    iter k 9991122706 ≠ iter k 89920104353 ∧
    iter k 39954181906 ≠ iter k 359587637153 :=
  ⟨cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ529
