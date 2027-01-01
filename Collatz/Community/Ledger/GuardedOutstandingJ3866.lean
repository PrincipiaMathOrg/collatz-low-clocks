set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3866.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3866, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3866 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3866.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3866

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










/-- Cell 0 at j = 3866: u = 0 + 3866*2 = 7732, B = 4453714, arrivals 176/95. -/
theorem cell0_arrivals :
    iter 176 4453714 = 1 ∧ iter 95 40083425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4453714 ↔ P 40083425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4453714 ≠ iter k 40083425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3866: u = 1 + 3866*4 = 15465, B = 8907922, arrivals 109/128. -/
theorem cell1_arrivals :
    iter 109 8907922 = 1 ∧ iter 128 80171297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8907922 ↔ P 80171297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8907922 ≠ iter k 80171297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3866: u = 7 + 3866*8 = 30935, B = 17818642, arrivals 83/129. -/
theorem cell2_arrivals :
    iter 83 17818642 = 1 ∧ iter 129 160367777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17818642 ↔ P 160367777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 17818642 = iter 128 160367777 := by
  decide +kernel
/-- Cell 3 at j = 3866: u = 11 + 3866*16 = 61867, B = 35635474, arrivals 206/68. -/
theorem cell3_arrivals :
    iter 206 35635474 = 1 ∧ iter 68 320719265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35635474 ↔ P 320719265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 35635474 = iter 205 320719265 := by
  decide +kernel
/-- Cell 4 at j = 3866: u = 19 + 3866*32 = 123731, B = 71269138, arrivals 115/131. -/
theorem cell4_arrivals :
    iter 115 71269138 = 1 ∧ iter 131 641422241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71269138 ↔ P 641422241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 71269138 = iter 130 641422241 := by
  decide +kernel
/-- Cell 5 at j = 3866: u = 3 + 3866*64 = 247427, B = 142518034, arrivals 208/170. -/
theorem cell5_arrivals :
    iter 208 142518034 = 1 ∧ iter 170 1282662305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142518034 ↔ P 1282662305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 142518034 = iter 207 1282662305 := by
  decide +kernel
/-- Cell 6 at j = 3866: u = 99 + 3866*128 = 494947, B = 285089554, arrivals 125/133. -/
theorem cell6_arrivals :
    iter 125 285089554 = 1 ∧ iter 133 2565805985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285089554 ↔ P 2565805985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 285089554 = iter 132 2565805985 := by
  decide +kernel
/-- Cell 7 at j = 3866: u = 35 + 3866*256 = 989731, B = 570085138, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 570085138 = 1 ∧ iter 126 5130766241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570085138 ↔ P 5130766241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 82, value 38699. -/
theorem cell7_meet : iter 82 570085138 = iter 82 5130766241 := by
  decide +kernel
/-- Cell 8 at j = 3866: u = 419 + 3866*512 = 1979811, B = 1140371218, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1140371218 = 1 ∧ iter 135 10263340961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140371218 ↔ P 10263340961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 1462973420. -/
theorem cell8_meet : iter 25 1140371218 = iter 25 10263340961 := by
  decide +kernel
/-- Cell 9 at j = 3866: u = 675 + 3866*1024 = 3959459, B = 2280648466, arrivals 212/204. -/
theorem cell9_arrivals :
    iter 212 2280648466 = 1 ∧ iter 204 20525836193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2280648466 ↔ P 20525836193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2280648466 = iter 211 20525836193 := by
  decide +kernel
/-- Cell 10 at j = 3866: u = 163 + 3866*2048 = 7917731, B = 4560613138, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 4560613138 = 1 ∧ iter 121 41045518241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4560613138 ↔ P 41045518241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 911. -/
theorem cell10_meet : iter 92 4560613138 = iter 92 41045518241 := by
  decide +kernel
/-- Cell 11 at j = 3866: u = 1187 + 3866*4096 = 15836323, B = 9121722130, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 9121722130 = 1 ∧ iter 122 82095499169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9121722130 ↔ P 82095499169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 572042. -/
theorem cell11_meet : iter 52 9121722130 = iter 52 82095499169 := by
  decide +kernel
/-- Cell 12 at j = 3866: u = 7331 + 3866*8192 = 31677603, B = 18246299410, arrivals 139/226. -/
theorem cell12_arrivals :
    iter 139 18246299410 = 1 ∧ iter 226 164216694689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18246299410 ↔ P 164216694689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18246299410 ≠ iter k 164216694689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3866: u = 3235 + 3866*16384 = 63343779, B = 36486016786, arrivals 140/178. -/
theorem cell13_arrivals :
    iter 140 36486016786 = 1 ∧ iter 178 328374151073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36486016786 ↔ P 328374151073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 36486016786 = iter 177 328374151073 := by
  decide +kernel
/-- Cell 14 at j = 3866: u = 11427 + 3866*32768 = 126692515, B = 72974888722, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 72974888722 = 1 ∧ iter 217 656773998497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72974888722 ↔ P 656773998497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 195259646. -/
theorem cell14_meet : iter 45 72974888722 = iter 45 656773998497 := by
  decide +kernel
/-- Cell 16 at j = 3866: u = 27811 + 3866*131072 = 506752163, B = 291889245970, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 291889245970 = 1 ∧ iter 211 2627003213729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291889245970 ↔ P 2627003213729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 91421498. -/
theorem cell16_meet : iter 37 291889245970 = iter 37 2627003213729 := by
  decide +kernel
/-- Cell 17 at j = 3866: u = 224419 + 3866*262144 = 1013673123, B = 583875718930, arrivals 144/266. -/
theorem cell17_arrivals :
    iter 144 583875718930 = 1 ∧ iter 266 5254881470369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583875718930 ↔ P 5254881470369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 583875718930 = iter 265 5254881470369 := by
  decide +kernel
/-- Cell 18 at j = 3866: u = 93347 + 3866*524288 = 2026990755, B = 1167546674962, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 1167546674962 = 1 ∧ iter 183 10507920074657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167546674962 ↔ P 10507920074657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 4655. -/
theorem cell18_meet : iter 123 1167546674962 = iter 123 10507920074657 := by
  decide +kernel
/-- Cell 28 at j = 3866: u = 409824419 + 3866*452984832 = 1751649184931, B = 1008949930520338, arrivals 226/291. -/
theorem cell28_arrivals :
    iter 226 1008949930520338 = 1 ∧ iter 291 9080549374683041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008949930520338 ↔ P 9080549374683041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1008949930520338 ≠ iter k 9080549374683041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3866: [0, 1, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4453714 ≠ iter k 40083425 ∧
    iter k 8907922 ≠ iter k 80171297 ∧
    iter k 18246299410 ≠ iter k 164216694689 ∧
    iter k 1008949930520338 ≠ iter k 9080549374683041 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3866
