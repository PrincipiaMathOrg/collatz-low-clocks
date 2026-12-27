set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3104.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3104, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3104 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3104.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3104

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










/-- Cell 0 at j = 3104: u = 0 + 3104*2 = 6208, B = 3575890, arrivals 52/106. -/
theorem cell0_arrivals :
    iter 52 3575890 = 1 ∧ iter 106 32183009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3575890 ↔ P 32183009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3575890 = iter 105 32183009 := by
  decide +kernel
/-- Cell 1 at j = 3104: u = 1 + 3104*4 = 12417, B = 7152274, arrivals 69/115. -/
theorem cell1_arrivals :
    iter 69 7152274 = 1 ∧ iter 115 64370465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7152274 ↔ P 64370465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7152274 = iter 114 64370465 := by
  decide +kernel
/-- Cell 2 at j = 3104: u = 7 + 3104*8 = 24839, B = 14307346, arrivals 154/97. -/
theorem cell2_arrivals :
    iter 154 14307346 = 1 ∧ iter 97 128766113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14307346 ↔ P 128766113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14307346 ≠ iter k 128766113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3104: u = 11 + 3104*16 = 49675, B = 28612882, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 28612882 = 1 ∧ iter 120 257515937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28612882 ↔ P 257515937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 9335. -/
theorem cell3_meet : iter 94 28612882 = iter 94 257515937 := by
  decide +kernel
/-- Cell 4 at j = 3104: u = 19 + 3104*32 = 99347, B = 57223954, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 57223954 = 1 ∧ iter 156 515015585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57223954 ↔ P 515015585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 38. -/
theorem cell4_meet : iter 141 57223954 = iter 141 515015585 := by
  decide +kernel
/-- Cell 5 at j = 3104: u = 3 + 3104*64 = 198659, B = 114427666, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 114427666 = 1 ∧ iter 157 1029848993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114427666 ↔ P 1029848993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 28997210. -/
theorem cell5_meet : iter 21 114427666 = iter 21 1029848993 := by
  decide +kernel
/-- Cell 6 at j = 3104: u = 99 + 3104*128 = 397411, B = 228908818, arrivals 299/299. -/
theorem cell6_arrivals :
    iter 299 228908818 = 1 ∧ iter 299 2060179361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228908818 ↔ P 2060179361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 13765565. -/
theorem cell6_meet : iter 31 228908818 = iter 31 2060179361 := by
  decide +kernel
/-- Cell 7 at j = 3104: u = 35 + 3104*256 = 794659, B = 457723666, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 457723666 = 1 ∧ iter 121 4119512993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457723666 ↔ P 4119512993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45824051. -/
theorem cell7_meet : iter 16 457723666 = iter 16 4119512993 := by
  decide +kernel
/-- Cell 8 at j = 3104: u = 419 + 3104*512 = 1589667, B = 915648274, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 915648274 = 1 ∧ iter 106 8240834465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915648274 ↔ P 8240834465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 68751164. -/
theorem cell8_meet : iter 18 915648274 = iter 18 8240834465 := by
  decide +kernel
/-- Cell 9 at j = 3104: u = 675 + 3104*1024 = 3179171, B = 1831202578, arrivals 123/188. -/
theorem cell9_arrivals :
    iter 123 1831202578 = 1 ∧ iter 188 16480823201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1831202578 ↔ P 16480823201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1831202578 ≠ iter k 16480823201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3104: u = 163 + 3104*2048 = 6357155, B = 3661721362, arrivals 78/200. -/
theorem cell10_arrivals :
    iter 78 3661721362 = 1 ∧ iter 200 32955492257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3661721362 ↔ P 32955492257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3661721362 = iter 199 32955492257 := by
  decide +kernel
/-- Cell 11 at j = 3104: u = 1187 + 3104*4096 = 12715171, B = 7323938578, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7323938578 = 1 ∧ iter 125 65915447201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7323938578 ↔ P 65915447201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 101, value 692. -/
theorem cell11_meet : iter 101 7323938578 = iter 101 65915447201 := by
  decide +kernel
/-- Cell 12 at j = 3104: u = 7331 + 3104*8192 = 25435299, B = 14650732306, arrivals 107/118. -/
theorem cell12_arrivals :
    iter 107 14650732306 = 1 ∧ iter 118 131856590753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14650732306 ↔ P 131856590753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14650732306 ≠ iter k 131856590753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3104: u = 3235 + 3104*16384 = 50859171, B = 29294882578, arrivals 203/165. -/
theorem cell13_arrivals :
    iter 203 29294882578 = 1 ∧ iter 165 263653943201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29294882578 ↔ P 263653943201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 29294882578 = iter 202 263653943201 := by
  decide +kernel
/-- Cell 14 at j = 3104: u = 11427 + 3104*32768 = 101723299, B = 58592620306, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 58592620306 = 1 ∧ iter 193 527333582753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58592620306 ↔ P 527333582753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 88186988. -/
theorem cell14_meet : iter 49 58592620306 = iter 49 527333582753 := by
  decide +kernel
/-- Cell 16 at j = 3104: u = 27811 + 3104*131072 = 406875299, B = 234360172306, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 234360172306 = 1 ∧ iter 225 2109241550753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234360172306 ↔ P 2109241550753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 14384. -/
theorem cell16_meet : iter 146 234360172306 = iter 146 2109241550753 := by
  decide +kernel
/-- Cell 17 at j = 3104: u = 224419 + 3104*262144 = 813919395, B = 468817571602, arrivals 112/318. -/
theorem cell17_arrivals :
    iter 112 468817571602 = 1 ∧ iter 318 4219358144417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468817571602 ↔ P 4219358144417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 317, value 2. -/
theorem cell17_meet : iter 317 468817571602 = iter 317 4219358144417 := by
  decide +kernel
/-- Cell 18 at j = 3104: u = 93347 + 3104*524288 = 1627483299, B = 937430380306, arrivals 208/170. -/
theorem cell18_arrivals :
    iter 208 937430380306 = 1 ∧ iter 170 8436873422753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937430380306 ↔ P 8436873422753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 937430380306 = iter 207 8436873422753 := by
  decide +kernel
/-- Cell 28 at j = 3104: u = 409824419 + 3104*452984832 = 1406474742947, B = 810129451937554, arrivals 324/316. -/
theorem cell28_arrivals :
    iter 324 810129451937554 = 1 ∧ iter 316 7291165067437985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810129451937554 ↔ P 7291165067437985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 323, value 2. -/
theorem cell28_meet : iter 323 810129451937554 = iter 323 7291165067437985 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3104: [2, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14307346 ≠ iter k 128766113 ∧
    iter k 1831202578 ≠ iter k 16480823201 ∧
    iter k 14650732306 ≠ iter k 131856590753 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3104
