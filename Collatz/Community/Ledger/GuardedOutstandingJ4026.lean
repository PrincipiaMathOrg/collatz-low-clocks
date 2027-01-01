set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4026.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4026, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4026 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4026.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4026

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










/-- Cell 0 at j = 4026: u = 0 + 4026*2 = 8052, B = 4638034, arrivals 70/108. -/
theorem cell0_arrivals :
    iter 70 4638034 = 1 ∧ iter 108 41742305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4638034 ↔ P 41742305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 4638034 = iter 107 41742305 := by
  decide +kernel
/-- Cell 1 at j = 4026: u = 1 + 4026*4 = 16105, B = 9276562, arrivals 109/212. -/
theorem cell1_arrivals :
    iter 109 9276562 = 1 ∧ iter 212 83489057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9276562 ↔ P 83489057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9276562 ≠ iter k 83489057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4026: u = 7 + 4026*8 = 32215, B = 18555922, arrivals 72/232. -/
theorem cell2_arrivals :
    iter 72 18555922 = 1 ∧ iter 232 167003297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18555922 ↔ P 167003297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 231, value 2. -/
theorem cell2_meet : iter 231 18555922 = iter 231 167003297 := by
  decide +kernel
/-- Cell 3 at j = 4026: u = 11 + 4026*16 = 64427, B = 37110034, arrivals 111/252. -/
theorem cell3_arrivals :
    iter 111 37110034 = 1 ∧ iter 252 333990305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37110034 ↔ P 333990305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37110034 ≠ iter k 333990305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4026: u = 19 + 4026*32 = 128851, B = 74218258, arrivals 66/112. -/
theorem cell4_arrivals :
    iter 66 74218258 = 1 ∧ iter 112 667964321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74218258 ↔ P 667964321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 74218258 = iter 111 667964321 := by
  decide +kernel
/-- Cell 5 at j = 4026: u = 3 + 4026*64 = 257667, B = 148416274, arrivals 216/216. -/
theorem cell5_arrivals :
    iter 216 148416274 = 1 ∧ iter 216 1335746465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148416274 ↔ P 1335746465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 7933421. -/
theorem cell5_meet : iter 28 148416274 = iter 28 1335746465 := by
  decide +kernel
/-- Cell 6 at j = 4026: u = 99 + 4026*128 = 515427, B = 296886034, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 296886034 = 1 ∧ iter 171 2671974305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296886034 ↔ P 2671974305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 182. -/
theorem cell6_meet : iter 111 296886034 = iter 111 2671974305 := by
  decide +kernel
/-- Cell 7 at j = 4026: u = 35 + 4026*256 = 1030691, B = 593678098, arrivals 172/115. -/
theorem cell7_arrivals :
    iter 172 593678098 = 1 ∧ iter 115 5343102881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593678098 ↔ P 5343102881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 593678098 ≠ iter k 5343102881 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4026: u = 419 + 4026*512 = 2061731, B = 1187557138, arrivals 116/173. -/
theorem cell8_arrivals :
    iter 116 1187557138 = 1 ∧ iter 173 10688014241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187557138 ↔ P 10688014241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1187557138 ≠ iter k 10688014241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4026: u = 675 + 4026*1024 = 4123299, B = 2375020306, arrivals 117/144. -/
theorem cell9_arrivals :
    iter 117 2375020306 = 1 ∧ iter 144 21375182753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2375020306 ↔ P 21375182753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2375020306 ≠ iter k 21375182753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4026: u = 163 + 4026*2048 = 8245411, B = 4749356818, arrivals 175/213. -/
theorem cell10_arrivals :
    iter 175 4749356818 = 1 ∧ iter 213 42744211361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4749356818 ↔ P 42744211361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4749356818 = iter 212 42744211361 := by
  decide +kernel
/-- Cell 11 at j = 4026: u = 1187 + 4026*4096 = 16491683, B = 9499209490, arrivals 222/119. -/
theorem cell11_arrivals :
    iter 222 9499209490 = 1 ∧ iter 119 85492885409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9499209490 ↔ P 85492885409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9499209490 ≠ iter k 85492885409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4026: u = 7331 + 4026*8192 = 32988323, B = 19001274130, arrivals 139/204. -/
theorem cell12_arrivals :
    iter 139 19001274130 = 1 ∧ iter 204 171011467169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19001274130 ↔ P 171011467169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19001274130 ≠ iter k 171011467169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4026: u = 3235 + 4026*16384 = 65965219, B = 37995966226, arrivals 178/151. -/
theorem cell13_arrivals :
    iter 178 37995966226 = 1 ∧ iter 151 341963696033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37995966226 ↔ P 341963696033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37995966226 ≠ iter k 341963696033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4026: u = 11427 + 4026*32768 = 131935395, B = 75994787602, arrivals 133/290. -/
theorem cell14_arrivals :
    iter 133 75994787602 = 1 ∧ iter 290 683953088417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75994787602 ↔ P 683953088417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75994787602 ≠ iter k 683953088417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4026: u = 27811 + 4026*131072 = 527723683, B = 303968841490, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 303968841490 = 1 ∧ iter 181 2735719573409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303968841490 ↔ P 2735719573409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 17912. -/
theorem cell16_meet : iter 89 303968841490 = iter 89 2735719573409 := by
  decide +kernel
/-- Cell 17 at j = 4026: u = 224419 + 4026*262144 = 1055616163, B = 608034909970, arrivals 155/182. -/
theorem cell17_arrivals :
    iter 155 608034909970 = 1 ∧ iter 182 5472314189729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608034909970 ↔ P 5472314189729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 608034909970 ≠ iter k 5472314189729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4026: u = 93347 + 4026*524288 = 2110876835, B = 1215865057042, arrivals 183/210. -/
theorem cell18_arrivals :
    iter 183 1215865057042 = 1 ∧ iter 210 10942785513377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215865057042 ↔ P 10942785513377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1215865057042 ≠ iter k 10942785513377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4026: u = 409824419 + 4026*452984832 = 1824126758051, B = 1050697012637458, arrivals 180/280. -/
theorem cell28_arrivals :
    iter 180 1050697012637458 = 1 ∧ iter 280 9456273113737121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050697012637458 ↔ P 9456273113737121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 1050697012637458 = iter 279 9456273113737121 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 4026: [1, 3, 7, 8, 9, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9276562 ≠ iter k 83489057 ∧
    iter k 37110034 ≠ iter k 333990305 ∧
    iter k 593678098 ≠ iter k 5343102881 ∧
    iter k 1187557138 ≠ iter k 10688014241 ∧
    iter k 2375020306 ≠ iter k 21375182753 ∧
    iter k 9499209490 ≠ iter k 85492885409 ∧
    iter k 19001274130 ≠ iter k 171011467169 ∧
    iter k 37995966226 ≠ iter k 341963696033 ∧
    iter k 75994787602 ≠ iter k 683953088417 ∧
    iter k 608034909970 ≠ iter k 5472314189729 ∧
    iter k 1215865057042 ≠ iter k 10942785513377 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4026
