set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1772.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1772, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1772 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1772.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1772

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










/-- Cell 0 at j = 1772: u = 0 + 1772*2 = 3544, B = 2041426, arrivals 121/110. -/
theorem cell0_arrivals :
    iter 121 2041426 = 1 ∧ iter 110 18372833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2041426 ↔ P 18372833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2041426 ≠ iter k 18372833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1772: u = 1 + 1772*4 = 7089, B = 4083346, arrivals 122/187. -/
theorem cell1_arrivals :
    iter 122 4083346 = 1 ∧ iter 187 36750113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4083346 ↔ P 36750113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4083346 ≠ iter k 36750113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1772: u = 7 + 1772*8 = 14183, B = 8169490, arrivals 123/131. -/
theorem cell2_arrivals :
    iter 123 8169490 = 1 ∧ iter 131 73525409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8169490 ↔ P 73525409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 8169490 = iter 130 73525409 := by
  decide +kernel
/-- Cell 3 at j = 1772: u = 11 + 1772*16 = 28363, B = 16337170, arrivals 86/151. -/
theorem cell3_arrivals :
    iter 86 16337170 = 1 ∧ iter 151 147034529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16337170 ↔ P 147034529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16337170 ≠ iter k 147034529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1772: u = 19 + 1772*32 = 56723, B = 32672530, arrivals 152/133. -/
theorem cell4_arrivals :
    iter 152 32672530 = 1 ∧ iter 133 294052769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32672530 ↔ P 294052769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32672530 ≠ iter k 294052769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1772: u = 3 + 1772*64 = 113411, B = 65324818, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 65324818 = 1 ∧ iter 88 587923361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65324818 ↔ P 587923361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 9218. -/
theorem cell5_meet : iter 54 65324818 = iter 54 587923361 := by
  decide +kernel
/-- Cell 6 at j = 1772: u = 99 + 1772*128 = 226915, B = 130703122, arrivals 154/154. -/
theorem cell6_arrivals :
    iter 154 130703122 = 1 ∧ iter 154 1176328097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130703122 ↔ P 1176328097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 16560794. -/
theorem cell6_meet : iter 22 130703122 = iter 22 1176328097 := by
  decide +kernel
/-- Cell 7 at j = 1772: u = 35 + 1772*256 = 453667, B = 261312274, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 261312274 = 1 ∧ iter 90 2351810465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261312274 ↔ P 2351810465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26160734. -/
theorem cell7_meet : iter 16 261312274 = iter 16 2351810465 := by
  decide +kernel
/-- Cell 8 at j = 1772: u = 419 + 1772*512 = 907683, B = 522825490, arrivals 118/129. -/
theorem cell8_arrivals :
    iter 118 522825490 = 1 ∧ iter 129 4705429409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522825490 ↔ P 4705429409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 522825490 ≠ iter k 4705429409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1772: u = 675 + 1772*1024 = 1815203, B = 1045557010, arrivals 92/176. -/
theorem cell9_arrivals :
    iter 92 1045557010 = 1 ∧ iter 176 9410013089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045557010 ↔ P 9410013089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 1045557010 = iter 175 9410013089 := by
  decide +kernel
/-- Cell 10 at j = 1772: u = 163 + 1772*2048 = 3629219, B = 2090430226, arrivals 93/166. -/
theorem cell10_arrivals :
    iter 93 2090430226 = 1 ∧ iter 166 18813872033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2090430226 ↔ P 18813872033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2090430226 ≠ iter k 18813872033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1772: u = 1187 + 1772*4096 = 7259299, B = 4181356306, arrivals 86/140. -/
theorem cell11_arrivals :
    iter 86 4181356306 = 1 ∧ iter 140 37632206753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4181356306 ↔ P 37632206753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 4181356306 = iter 139 37632206753 := by
  decide +kernel
/-- Cell 12 at j = 1772: u = 7331 + 1772*8192 = 14523555, B = 8365567762, arrivals 141/141. -/
theorem cell12_arrivals :
    iter 141 8365567762 = 1 ∧ iter 141 75290109857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8365567762 ↔ P 75290109857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 2240912. -/
theorem cell12_meet : iter 61 8365567762 = iter 61 75290109857 := by
  decide +kernel
/-- Cell 13 at j = 1772: u = 3235 + 1772*16384 = 29035683, B = 16724553490, arrivals 123/226. -/
theorem cell13_arrivals :
    iter 123 16724553490 = 1 ∧ iter 226 150520981409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16724553490 ↔ P 150520981409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16724553490 ≠ iter k 150520981409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1772: u = 11427 + 1772*32768 = 58076323, B = 33451962130, arrivals 200/200. -/
theorem cell14_arrivals :
    iter 200 33451962130 = 1 ∧ iter 200 301067659169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33451962130 ↔ P 301067659169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 83818874. -/
theorem cell14_meet : iter 34 33451962130 = iter 34 301067659169 := by
  decide +kernel
/-- Cell 16 at j = 1772: u = 27811 + 1772*131072 = 232287395, B = 133797539602, arrivals 248/229. -/
theorem cell16_arrivals :
    iter 248 133797539602 = 1 ∧ iter 229 1204177856417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133797539602 ↔ P 1204177856417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 133797539602 ≠ iter k 1204177856417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1772: u = 224419 + 1772*262144 = 464743587, B = 267692306194, arrivals 165/249. -/
theorem cell17_arrivals :
    iter 165 267692306194 = 1 ∧ iter 249 2409230755745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267692306194 ↔ P 2409230755745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 248, value 2. -/
theorem cell17_meet : iter 248 267692306194 = iter 248 2409230755745 := by
  decide +kernel
/-- Cell 18 at j = 1772: u = 93347 + 1772*524288 = 929131683, B = 535179849490, arrivals 177/250. -/
theorem cell18_arrivals :
    iter 177 535179849490 = 1 ∧ iter 250 4816618645409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535179849490 ↔ P 4816618645409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 535179849490 ≠ iter k 4816618645409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1772: u = 409824419 + 1772*452984832 = 803098946723, B = 462584993312530, arrivals 152/236. -/
theorem cell28_arrivals :
    iter 152 462584993312530 = 1 ∧ iter 236 4163264939812769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462584993312530 ↔ P 4163264939812769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 462584993312530 = iter 235 4163264939812769 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1772: [0, 1, 3, 4, 8, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2041426 ≠ iter k 18372833 ∧
    iter k 4083346 ≠ iter k 36750113 ∧
    iter k 16337170 ≠ iter k 147034529 ∧
    iter k 32672530 ≠ iter k 294052769 ∧
    iter k 522825490 ≠ iter k 4705429409 ∧
    iter k 2090430226 ≠ iter k 18813872033 ∧
    iter k 16724553490 ≠ iter k 150520981409 ∧
    iter k 133797539602 ≠ iter k 1204177856417 ∧
    iter k 535179849490 ≠ iter k 4816618645409 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1772
