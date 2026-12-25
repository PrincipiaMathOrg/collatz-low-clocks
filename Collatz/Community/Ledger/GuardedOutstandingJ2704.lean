set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2704.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2704, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2704 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2704.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2704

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










/-- Cell 0 at j = 2704: u = 0 + 2704*2 = 5408, B = 3115090, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3115090 = 1 ∧ iter 147 28035809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3115090 ↔ P 28035809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 3008. -/
theorem cell0_meet : iter 75 3115090 = iter 75 28035809 := by
  decide +kernel
/-- Cell 1 at j = 2704: u = 1 + 2704*4 = 10817, B = 6230674, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 6230674 = 1 ∧ iter 148 56076065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6230674 ↔ P 56076065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 182. -/
theorem cell1_meet : iter 88 6230674 = iter 88 56076065 := by
  decide +kernel
/-- Cell 2 at j = 2704: u = 7 + 2704*8 = 21639, B = 12464146, arrivals 195/92. -/
theorem cell2_arrivals :
    iter 195 12464146 = 1 ∧ iter 92 112177313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12464146 ↔ P 112177313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12464146 ≠ iter k 112177313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2704: u = 11 + 2704*16 = 43275, B = 24926482, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 24926482 = 1 ∧ iter 150 224338337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24926482 ↔ P 224338337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 2997938. -/
theorem cell3_meet : iter 30 24926482 = iter 30 224338337 := by
  decide +kernel
/-- Cell 4 at j = 2704: u = 19 + 2704*32 = 86547, B = 49851154, arrivals 170/151. -/
theorem cell4_arrivals :
    iter 170 49851154 = 1 ∧ iter 151 448660385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49851154 ↔ P 448660385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49851154 ≠ iter k 448660385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2704: u = 3 + 2704*64 = 173059, B = 99682066, arrivals 109/125. -/
theorem cell5_arrivals :
    iter 109 99682066 = 1 ∧ iter 125 897138593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99682066 ↔ P 897138593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 99682066 = iter 124 897138593 := by
  decide +kernel
/-- Cell 6 at j = 2704: u = 99 + 2704*128 = 346211, B = 199417618, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 199417618 = 1 ∧ iter 180 1794758561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199417618 ↔ P 1794758561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 40473317. -/
theorem cell6_meet : iter 34 199417618 = iter 34 1794758561 := by
  decide +kernel
/-- Cell 7 at j = 2704: u = 35 + 2704*256 = 692259, B = 398741266, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 398741266 = 1 ∧ iter 154 3588671393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398741266 ↔ P 3588671393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39919151. -/
theorem cell7_meet : iter 16 398741266 = iter 16 3588671393 := by
  decide +kernel
/-- Cell 8 at j = 2704: u = 419 + 2704*512 = 1384867, B = 797683474, arrivals 228/228. -/
theorem cell8_arrivals :
    iter 228 797683474 = 1 ∧ iter 228 7179151265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797683474 ↔ P 7179151265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 59893814. -/
theorem cell8_meet : iter 18 797683474 = iter 18 7179151265 := by
  decide +kernel
/-- Cell 9 at j = 2704: u = 675 + 2704*1024 = 2769571, B = 1595272978, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 1595272978 = 1 ∧ iter 175 14357456801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1595272978 ↔ P 14357456801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 64, value 53417. -/
theorem cell9_meet : iter 64 1595272978 = iter 64 14357456801 := by
  decide +kernel
/-- Cell 10 at j = 2704: u = 163 + 2704*2048 = 5537955, B = 3189862162, arrivals 114/130. -/
theorem cell10_arrivals :
    iter 114 3189862162 = 1 ∧ iter 130 28708759457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3189862162 ↔ P 28708759457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 3189862162 = iter 129 28708759457 := by
  decide +kernel
/-- Cell 11 at j = 2704: u = 1187 + 2704*4096 = 11076771, B = 6380220178, arrivals 158/242. -/
theorem cell11_arrivals :
    iter 158 6380220178 = 1 ∧ iter 242 57421981601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6380220178 ↔ P 57421981601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 6380220178 = iter 241 57421981601 := by
  decide +kernel
/-- Cell 12 at j = 2704: u = 7331 + 2704*8192 = 22158499, B = 12763295506, arrivals 178/216. -/
theorem cell12_arrivals :
    iter 178 12763295506 = 1 ∧ iter 216 114869659553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12763295506 ↔ P 114869659553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12763295506 = iter 215 114869659553 := by
  decide +kernel
/-- Cell 13 at j = 2704: u = 3235 + 2704*16384 = 44305571, B = 25520008978, arrivals 187/168. -/
theorem cell13_arrivals :
    iter 187 25520008978 = 1 ∧ iter 168 229680080801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25520008978 ↔ P 229680080801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25520008978 ≠ iter k 229680080801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2704: u = 11427 + 2704*32768 = 88616099, B = 51042873106, arrivals 134/234. -/
theorem cell14_arrivals :
    iter 134 51042873106 = 1 ∧ iter 234 459385857953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51042873106 ↔ P 459385857953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 51042873106 = iter 233 459385857953 := by
  decide +kernel
/-- Cell 16 at j = 2704: u = 27811 + 2704*131072 = 354446499, B = 204161183506, arrivals 171/201. -/
theorem cell16_arrivals :
    iter 171 204161183506 = 1 ∧ iter 201 1837450651553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204161183506 ↔ P 1837450651553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 204161183506 = iter 200 1837450651553 := by
  decide +kernel
/-- Cell 17 at j = 2704: u = 224419 + 2704*262144 = 709061795, B = 408419594002, arrivals 340/137. -/
theorem cell17_arrivals :
    iter 340 408419594002 = 1 ∧ iter 137 3675776346017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408419594002 ↔ P 3675776346017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 408419594002 ≠ iter k 3675776346017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2704: u = 93347 + 2704*524288 = 1417768099, B = 816634425106, arrivals 184/257. -/
theorem cell18_arrivals :
    iter 184 816634425106 = 1 ∧ iter 257 7349709825953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816634425106 ↔ P 7349709825953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 816634425106 ≠ iter k 7349709825953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2704: u = 409824419 + 2704*452984832 = 1225280810147, B = 705761746644754, arrivals 143/143. -/
theorem cell28_arrivals :
    iter 143 705761746644754 = 1 ∧ iter 143 6351855719802785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705761746644754 ↔ P 6351855719802785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 59012931719. -/
theorem cell28_meet : iter 50 705761746644754 = iter 50 6351855719802785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2704: [2, 4, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12464146 ≠ iter k 112177313 ∧
    iter k 49851154 ≠ iter k 448660385 ∧
    iter k 25520008978 ≠ iter k 229680080801 ∧
    iter k 408419594002 ≠ iter k 3675776346017 ∧
    iter k 816634425106 ≠ iter k 7349709825953 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2704
