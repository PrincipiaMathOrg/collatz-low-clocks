set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3858.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3858, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3858 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3858.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3858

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










/-- Cell 0 at j = 3858: u = 0 + 3858*2 = 7716, B = 4444498, arrivals 146/184. -/
theorem cell0_arrivals :
    iter 146 4444498 = 1 ∧ iter 184 40000481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4444498 ↔ P 40000481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4444498 = iter 183 40000481 := by
  decide +kernel
/-- Cell 1 at j = 3858: u = 1 + 3858*4 = 15433, B = 8889490, arrivals 120/185. -/
theorem cell1_arrivals :
    iter 120 8889490 = 1 ∧ iter 185 80005409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8889490 ↔ P 80005409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8889490 ≠ iter k 80005409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3858: u = 7 + 3858*8 = 30871, B = 17781778, arrivals 129/167. -/
theorem cell2_arrivals :
    iter 129 17781778 = 1 ∧ iter 167 160036001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17781778 ↔ P 160036001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17781778 = iter 166 160036001 := by
  decide +kernel
/-- Cell 3 at j = 3858: u = 11 + 3858*16 = 61739, B = 35561746, arrivals 87/149. -/
theorem cell3_arrivals :
    iter 87 35561746 = 1 ∧ iter 149 320055713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35561746 ↔ P 320055713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 35561746 = iter 148 320055713 := by
  decide +kernel
/-- Cell 4 at j = 3858: u = 19 + 3858*32 = 123475, B = 71121682, arrivals 85/196. -/
theorem cell4_arrivals :
    iter 85 71121682 = 1 ∧ iter 196 640095137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71121682 ↔ P 640095137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71121682 ≠ iter k 640095137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3858: u = 3 + 3858*64 = 246915, B = 142223122, arrivals 227/151. -/
theorem cell5_arrivals :
    iter 227 142223122 = 1 ∧ iter 151 1280008097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142223122 ↔ P 1280008097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 226, value 2. -/
theorem cell5_meet : iter 226 142223122 = iter 226 1280008097 := by
  decide +kernel
/-- Cell 6 at j = 3858: u = 99 + 3858*128 = 493923, B = 284499730, arrivals 144/133. -/
theorem cell6_arrivals :
    iter 144 284499730 = 1 ∧ iter 133 2560497569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284499730 ↔ P 2560497569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 284499730 ≠ iter k 2560497569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3858: u = 35 + 3858*256 = 987683, B = 568905490, arrivals 88/191. -/
theorem cell7_arrivals :
    iter 88 568905490 = 1 ∧ iter 191 5120149409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568905490 ↔ P 5120149409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 568905490 ≠ iter k 5120149409 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3858: u = 419 + 3858*512 = 1975715, B = 1138011922, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1138011922 = 1 ∧ iter 119 10242107297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138011922 ↔ P 10242107297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 192256355. -/
theorem cell8_meet : iter 20 1138011922 = iter 20 10242107297 := by
  decide +kernel
/-- Cell 9 at j = 3858: u = 675 + 3858*1024 = 3951267, B = 2275929874, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2275929874 = 1 ∧ iter 155 20483368865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2275929874 ↔ P 20483368865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 2890244. -/
theorem cell9_meet : iter 54 2275929874 = iter 54 20483368865 := by
  decide +kernel
/-- Cell 10 at j = 3858: u = 163 + 3858*2048 = 7901347, B = 4551175954, arrivals 194/156. -/
theorem cell10_arrivals :
    iter 194 4551175954 = 1 ∧ iter 156 40960583585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4551175954 ↔ P 40960583585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4551175954 = iter 193 40960583585 := by
  decide +kernel
/-- Cell 11 at j = 3858: u = 1187 + 3858*4096 = 15803555, B = 9102847762, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9102847762 = 1 ∧ iter 195 81925629857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9102847762 ↔ P 81925629857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 292278980. -/
theorem cell11_meet : iter 43 9102847762 = iter 43 81925629857 := by
  decide +kernel
/-- Cell 12 at j = 3858: u = 7331 + 3858*8192 = 31612067, B = 18208550674, arrivals 280/196. -/
theorem cell12_arrivals :
    iter 280 18208550674 = 1 ∧ iter 196 163876956065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18208550674 ↔ P 163876956065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 279, value 2. -/
theorem cell12_meet : iter 279 18208550674 = iter 279 163876956065 := by
  decide +kernel
/-- Cell 13 at j = 3858: u = 3235 + 3858*16384 = 63212707, B = 36410519314, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 36410519314 = 1 ∧ iter 159 327694673825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36410519314 ↔ P 327694673825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 64949330. -/
theorem cell13_meet : iter 44 36410519314 = iter 44 327694673825 := by
  decide +kernel
/-- Cell 14 at j = 3858: u = 11427 + 3858*32768 = 126430371, B = 72823893778, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 72823893778 = 1 ∧ iter 160 655415044001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72823893778 ↔ P 655415044001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 24356954. -/
theorem cell14_meet : iter 48 72823893778 = iter 48 655415044001 := by
  decide +kernel
/-- Cell 16 at j = 3858: u = 27811 + 3858*131072 = 505703587, B = 291285266194, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 291285266194 = 1 ∧ iter 127 2621567395745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291285266194 ↔ P 2621567395745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 729858620. -/
theorem cell16_meet : iter 34 291285266194 = iter 34 2621567395745 := by
  decide +kernel
/-- Cell 17 at j = 3858: u = 224419 + 3858*262144 = 1011575971, B = 582667759378, arrivals 182/163. -/
theorem cell17_arrivals :
    iter 182 582667759378 = 1 ∧ iter 163 5244009834401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582667759378 ↔ P 5244009834401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 582667759378 ≠ iter k 5244009834401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3858: u = 93347 + 3858*524288 = 2022796451, B = 1165130755858, arrivals 129/145. -/
theorem cell18_arrivals :
    iter 129 1165130755858 = 1 ∧ iter 145 10486176802721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165130755858 ↔ P 10486176802721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 1165130755858 = iter 144 10486176802721 := by
  decide +kernel
/-- Cell 28 at j = 3858: u = 409824419 + 3858*452984832 = 1748025306275, B = 1006862576414482, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1006862576414482 = 1 ∧ iter 207 9061763187730337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006862576414482 ↔ P 9061763187730337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 118258319378. -/
theorem cell28_meet : iter 40 1006862576414482 = iter 40 9061763187730337 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3858: [1, 4, 6, 7, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8889490 ≠ iter k 80005409 ∧
    iter k 71121682 ≠ iter k 640095137 ∧
    iter k 284499730 ≠ iter k 2560497569 ∧
    iter k 568905490 ≠ iter k 5120149409 ∧
    iter k 582667759378 ≠ iter k 5244009834401 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3858
