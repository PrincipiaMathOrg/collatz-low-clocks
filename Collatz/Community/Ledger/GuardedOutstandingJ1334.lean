set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1334.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1334, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1334 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1334.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1334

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










/-- Cell 0 at j = 1334: u = 0 + 1334*2 = 2668, B = 1536850, arrivals 100/165. -/
theorem cell0_arrivals :
    iter 100 1536850 = 1 ∧ iter 165 13831649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1536850 ↔ P 13831649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1536850 ≠ iter k 13831649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1334: u = 1 + 1334*4 = 5337, B = 3074194, arrivals 74/212. -/
theorem cell1_arrivals :
    iter 74 3074194 = 1 ∧ iter 212 27667745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3074194 ↔ P 27667745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 211, value 2. -/
theorem cell1_meet : iter 211 3074194 = iter 211 27667745 := by
  decide +kernel
/-- Cell 2 at j = 1334: u = 7 + 1334*8 = 10679, B = 6151186, arrivals 72/121. -/
theorem cell2_arrivals :
    iter 72 6151186 = 1 ∧ iter 121 55360673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6151186 ↔ P 55360673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6151186 ≠ iter k 55360673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1334: u = 11 + 1334*16 = 21355, B = 12300562, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 12300562 = 1 ∧ iter 122 110705057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12300562 ↔ P 110705057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 155. -/
theorem cell3_meet : iter 67 12300562 = iter 67 110705057 := by
  decide +kernel
/-- Cell 4 at j = 1334: u = 19 + 1334*32 = 42707, B = 24599314, arrivals 150/142. -/
theorem cell4_arrivals :
    iter 150 24599314 = 1 ∧ iter 142 221393825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24599314 ↔ P 221393825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 24599314 = iter 149 221393825 := by
  decide +kernel
/-- Cell 5 at j = 1334: u = 3 + 1334*64 = 85379, B = 49178386, arrivals 67/170. -/
theorem cell5_arrivals :
    iter 67 49178386 = 1 ∧ iter 170 442605473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49178386 ↔ P 442605473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49178386 ≠ iter k 442605473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1334: u = 99 + 1334*128 = 170851, B = 98410258, arrivals 160/152. -/
theorem cell6_arrivals :
    iter 160 98410258 = 1 ∧ iter 152 885692321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98410258 ↔ P 885692321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 98410258 = iter 159 885692321 := by
  decide +kernel
/-- Cell 7 at j = 1334: u = 35 + 1334*256 = 341539, B = 196726546, arrivals 145/134. -/
theorem cell7_arrivals :
    iter 145 196726546 = 1 ∧ iter 134 1770538913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196726546 ↔ P 1770538913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 196726546 ≠ iter k 1770538913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1334: u = 419 + 1334*512 = 683427, B = 393654034, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 393654034 = 1 ∧ iter 165 3542886305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393654034 ↔ P 3542886305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 2999450. -/
theorem cell8_meet : iter 53 393654034 = iter 53 3542886305 := by
  decide +kernel
/-- Cell 9 at j = 1334: u = 675 + 1334*1024 = 1366691, B = 787214098, arrivals 220/182. -/
theorem cell9_arrivals :
    iter 220 787214098 = 1 ∧ iter 182 7084926881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787214098 ↔ P 7084926881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 787214098 = iter 219 7084926881 := by
  decide +kernel
/-- Cell 10 at j = 1334: u = 163 + 1334*2048 = 2732195, B = 1573744402, arrivals 175/167. -/
theorem cell10_arrivals :
    iter 175 1573744402 = 1 ∧ iter 167 14163699617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1573744402 ↔ P 14163699617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 1573744402 = iter 174 14163699617 := by
  decide +kernel
/-- Cell 11 at j = 1334: u = 1187 + 1334*4096 = 5465251, B = 3147984658, arrivals 157/119. -/
theorem cell11_arrivals :
    iter 157 3147984658 = 1 ∧ iter 119 28331861921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3147984658 ↔ P 28331861921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 3147984658 = iter 156 28331861921 := by
  decide +kernel
/-- Cell 12 at j = 1334: u = 7331 + 1334*8192 = 10935459, B = 6298824466, arrivals 223/223. -/
theorem cell12_arrivals :
    iter 223 6298824466 = 1 ∧ iter 223 56689420193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6298824466 ↔ P 56689420193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 3745298. -/
theorem cell12_meet : iter 44 6298824466 = iter 44 56689420193 := by
  decide +kernel
/-- Cell 13 at j = 1334: u = 3235 + 1334*16384 = 21859491, B = 12591066898, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 12591066898 = 1 ∧ iter 186 113319602081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12591066898 ↔ P 113319602081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 31979225. -/
theorem cell13_meet : iter 53 12591066898 = iter 53 113319602081 := by
  decide +kernel
/-- Cell 14 at j = 1334: u = 11427 + 1334*32768 = 43723939, B = 25184988946, arrivals 179/206. -/
theorem cell14_arrivals :
    iter 179 25184988946 = 1 ∧ iter 206 226664900513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25184988946 ↔ P 226664900513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25184988946 ≠ iter k 226664900513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1334: u = 27811 + 1334*131072 = 174877859, B = 100729646866, arrivals 143/181. -/
theorem cell16_arrivals :
    iter 143 100729646866 = 1 ∧ iter 181 906566821793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100729646866 ↔ P 906566821793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 100729646866 = iter 180 906566821793 := by
  decide +kernel
/-- Cell 17 at j = 1334: u = 224419 + 1334*262144 = 349924515, B = 201556520722, arrivals 136/155. -/
theorem cell17_arrivals :
    iter 136 201556520722 = 1 ∧ iter 155 1814008686497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201556520722 ↔ P 1814008686497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 201556520722 ≠ iter k 1814008686497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1334: u = 93347 + 1334*524288 = 699493539, B = 402908278546, arrivals 126/202. -/
theorem cell18_arrivals :
    iter 126 402908278546 = 1 ∧ iter 202 3626174506913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402908278546 ↔ P 3626174506913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 402908278546 = iter 201 3626174506913 := by
  decide +kernel
/-- Cell 28 at j = 1334: u = 409824419 + 1334*452984832 = 604691590307, B = 348302356016914, arrivals 261/234. -/
theorem cell28_arrivals :
    iter 261 348302356016914 = 1 ∧ iter 234 3134721204152225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348302356016914 ↔ P 3134721204152225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 348302356016914 ≠ iter k 3134721204152225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1334: [0, 2, 5, 7, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1536850 ≠ iter k 13831649 ∧
    iter k 6151186 ≠ iter k 55360673 ∧
    iter k 49178386 ≠ iter k 442605473 ∧
    iter k 196726546 ≠ iter k 1770538913 ∧
    iter k 25184988946 ≠ iter k 226664900513 ∧
    iter k 201556520722 ≠ iter k 1814008686497 ∧
    iter k 348302356016914 ≠ iter k 3134721204152225 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1334
