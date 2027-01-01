set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3645.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3645, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3645 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3645.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3645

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










/-- Cell 0 at j = 3645: u = 0 + 3645*2 = 7290, B = 4199122, arrivals 73/149. -/
theorem cell0_arrivals :
    iter 73 4199122 = 1 ∧ iter 149 37792097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4199122 ↔ P 37792097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4199122 = iter 148 37792097 := by
  decide +kernel
/-- Cell 1 at j = 3645: u = 1 + 3645*4 = 14581, B = 8398738, arrivals 150/177. -/
theorem cell1_arrivals :
    iter 150 8398738 = 1 ∧ iter 177 75588641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8398738 ↔ P 75588641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8398738 ≠ iter k 75588641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3645: u = 7 + 3645*8 = 29167, B = 16800274, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 16800274 = 1 ∧ iter 151 151202465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16800274 ↔ P 151202465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 182. -/
theorem cell2_meet : iter 91 16800274 = iter 91 151202465 := by
  decide +kernel
/-- Cell 3 at j = 3645: u = 11 + 3645*16 = 58331, B = 33598738, arrivals 160/95. -/
theorem cell3_arrivals :
    iter 160 33598738 = 1 ∧ iter 95 302388641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33598738 ↔ P 302388641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33598738 ≠ iter k 302388641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3645: u = 19 + 3645*32 = 116659, B = 67195666, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 67195666 = 1 ∧ iter 153 604760993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67195666 ↔ P 604760993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 1334. -/
theorem cell4_meet : iter 60 67195666 = iter 60 604760993 := by
  decide +kernel
/-- Cell 5 at j = 3645: u = 3 + 3645*64 = 233283, B = 134371090, arrivals 124/108. -/
theorem cell5_arrivals :
    iter 124 134371090 = 1 ∧ iter 108 1209339809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134371090 ↔ P 1209339809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 134371090 = iter 123 1209339809 := by
  decide +kernel
/-- Cell 6 at j = 3645: u = 99 + 3645*128 = 466659, B = 268795666, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 268795666 = 1 ∧ iter 155 2419160993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268795666 ↔ P 2419160993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 95, value 182. -/
theorem cell6_meet : iter 95 268795666 = iter 95 2419160993 := by
  decide +kernel
/-- Cell 7 at j = 3645: u = 35 + 3645*256 = 933155, B = 537497362, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 537497362 = 1 ∧ iter 129 4837476257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537497362 ↔ P 4837476257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 38308403. -/
theorem cell7_meet : iter 26 537497362 = iter 26 4837476257 := by
  decide +kernel
/-- Cell 8 at j = 3645: u = 419 + 3645*512 = 1866659, B = 1075195666, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1075195666 = 1 ∧ iter 157 9676760993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075195666 ↔ P 9676760993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 20. -/
theorem cell8_meet : iter 151 1075195666 = iter 151 9676760993 := by
  decide +kernel
/-- Cell 9 at j = 3645: u = 675 + 3645*1024 = 3733155, B = 2150297362, arrivals 158/185. -/
theorem cell9_arrivals :
    iter 158 2150297362 = 1 ∧ iter 185 19352676257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2150297362 ↔ P 19352676257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2150297362 ≠ iter k 19352676257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3645: u = 163 + 3645*2048 = 7465123, B = 4299910930, arrivals 132/186. -/
theorem cell10_arrivals :
    iter 132 4299910930 = 1 ∧ iter 186 38699198369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4299910930 ↔ P 38699198369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4299910930 = iter 185 38699198369 := by
  decide +kernel
/-- Cell 11 at j = 3645: u = 1187 + 3645*4096 = 14931107, B = 8600317714, arrivals 130/187. -/
theorem cell11_arrivals :
    iter 130 8600317714 = 1 ∧ iter 187 77402859425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8600317714 ↔ P 77402859425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8600317714 ≠ iter k 77402859425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3645: u = 7331 + 3645*8192 = 29867171, B = 17203490578, arrivals 207/215. -/
theorem cell12_arrivals :
    iter 207 17203490578 = 1 ∧ iter 215 154831415201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17203490578 ↔ P 154831415201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 17203490578 = iter 214 154831415201 := by
  decide +kernel
/-- Cell 13 at j = 3645: u = 3235 + 3645*16384 = 59722915, B = 34400399122, arrivals 208/189. -/
theorem cell13_arrivals :
    iter 208 34400399122 = 1 ∧ iter 189 309603592097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34400399122 ↔ P 309603592097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34400399122 ≠ iter k 309603592097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3645: u = 11427 + 3645*32768 = 119450787, B = 68803653394, arrivals 209/190. -/
theorem cell14_arrivals :
    iter 209 68803653394 = 1 ∧ iter 190 619232880545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68803653394 ↔ P 619232880545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68803653394 ≠ iter k 619232880545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3645: u = 27811 + 3645*131072 = 477785251, B = 275204304658, arrivals 230/211. -/
theorem cell16_arrivals :
    iter 230 275204304658 = 1 ∧ iter 211 2476838741921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275204304658 ↔ P 2476838741921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 275204304658 ≠ iter k 2476838741921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3645: u = 224419 + 3645*262144 = 955739299, B = 550505836306, arrivals 166/212. -/
theorem cell17_arrivals :
    iter 166 550505836306 = 1 ∧ iter 212 4954552526753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550505836306 ↔ P 4954552526753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 550505836306 = iter 211 4954552526753 := by
  decide +kernel
/-- Cell 18 at j = 3645: u = 93347 + 3645*524288 = 1911123107, B = 1100806909714, arrivals 213/189. -/
theorem cell18_arrivals :
    iter 213 1100806909714 = 1 ∧ iter 189 9907262187425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100806909714 ↔ P 9907262187425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1100806909714 = iter 212 9907262187425 := by
  decide +kernel
/-- Cell 28 at j = 3645: u = 409824419 + 3645*452984832 = 1651539537059, B = 951286773346066, arrivals 218/264. -/
theorem cell28_arrivals :
    iter 218 951286773346066 = 1 ∧ iter 264 8561580960114593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951286773346066 ↔ P 8561580960114593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 951286773346066 = iter 263 8561580960114593 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3645: [1, 3, 9, 11, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8398738 ≠ iter k 75588641 ∧
    iter k 33598738 ≠ iter k 302388641 ∧
    iter k 2150297362 ≠ iter k 19352676257 ∧
    iter k 8600317714 ≠ iter k 77402859425 ∧
    iter k 34400399122 ≠ iter k 309603592097 ∧
    iter k 68803653394 ≠ iter k 619232880545 ∧
    iter k 275204304658 ≠ iter k 2476838741921 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3645
