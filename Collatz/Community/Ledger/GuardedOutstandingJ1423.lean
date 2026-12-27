set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1423.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1423, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1423 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1423.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1423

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










/-- Cell 0 at j = 1423: u = 0 + 1423*2 = 2846, B = 1639378, arrivals 181/135. -/
theorem cell0_arrivals :
    iter 181 1639378 = 1 ∧ iter 135 14754401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1639378 ↔ P 14754401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 1639378 = iter 180 14754401 := by
  decide +kernel
/-- Cell 1 at j = 1423: u = 1 + 1423*4 = 5693, B = 3279250, arrivals 98/117. -/
theorem cell1_arrivals :
    iter 98 3279250 = 1 ∧ iter 117 29513249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3279250 ↔ P 29513249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3279250 ≠ iter k 29513249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1423: u = 7 + 1423*8 = 11391, B = 6561298, arrivals 64/324. -/
theorem cell2_arrivals :
    iter 64 6561298 = 1 ∧ iter 324 59051681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6561298 ↔ P 59051681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 323, value 2. -/
theorem cell2_meet : iter 323 6561298 = iter 323 59051681 := by
  decide +kernel
/-- Cell 3 at j = 1423: u = 11 + 1423*16 = 22779, B = 13120786, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 13120786 = 1 ∧ iter 157 118087073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13120786 ↔ P 118087073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 295886. -/
theorem cell3_meet : iter 34 13120786 = iter 34 118087073 := by
  decide +kernel
/-- Cell 4 at j = 1423: u = 19 + 1423*32 = 45555, B = 26239762, arrivals 158/158. -/
theorem cell4_arrivals :
    iter 158 26239762 = 1 ∧ iter 158 236157857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26239762 ↔ P 236157857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 8219. -/
theorem cell4_meet : iter 37 26239762 = iter 37 236157857 := by
  decide +kernel
/-- Cell 5 at j = 1423: u = 3 + 1423*64 = 91075, B = 52459282, arrivals 102/186. -/
theorem cell5_arrivals :
    iter 102 52459282 = 1 ∧ iter 186 472133537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52459282 ↔ P 472133537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 185, value 2. -/
theorem cell5_meet : iter 185 52459282 = iter 185 472133537 := by
  decide +kernel
/-- Cell 6 at j = 1423: u = 99 + 1423*128 = 182243, B = 104972050, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 104972050 = 1 ∧ iter 160 944748449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104972050 ↔ P 944748449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 5933. -/
theorem cell6_meet : iter 68 104972050 = iter 68 944748449 := by
  decide +kernel
/-- Cell 7 at j = 1423: u = 35 + 1423*256 = 364323, B = 209850130, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 209850130 = 1 ∧ iter 150 1888651169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209850130 ↔ P 1888651169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 47269595. -/
theorem cell7_meet : iter 18 209850130 = iter 18 1888651169 := by
  decide +kernel
/-- Cell 8 at j = 1423: u = 419 + 1423*512 = 728995, B = 419901202, arrivals 162/200. -/
theorem cell8_arrivals :
    iter 162 419901202 = 1 ∧ iter 200 3779110817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419901202 ↔ P 3779110817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 199, value 2. -/
theorem cell8_meet : iter 199 419901202 = iter 199 3779110817 := by
  decide +kernel
/-- Cell 9 at j = 1423: u = 675 + 1423*1024 = 1457827, B = 839708434, arrivals 293/293. -/
theorem cell9_arrivals :
    iter 293 839708434 = 1 ∧ iter 293 7557375905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839708434 ↔ P 7557375905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 2662895. -/
theorem cell9_meet : iter 40 839708434 = iter 40 7557375905 := by
  decide +kernel
/-- Cell 10 at j = 1423: u = 163 + 1423*2048 = 2914467, B = 1678733074, arrivals 191/210. -/
theorem cell10_arrivals :
    iter 191 1678733074 = 1 ∧ iter 210 15108597665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1678733074 ↔ P 15108597665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1678733074 ≠ iter k 15108597665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1423: u = 1187 + 1423*4096 = 5829795, B = 3357962002, arrivals 138/154. -/
theorem cell11_arrivals :
    iter 138 3357962002 = 1 ∧ iter 154 30221658017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3357962002 ↔ P 30221658017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 3357962002 = iter 153 30221658017 := by
  decide +kernel
/-- Cell 12 at j = 1423: u = 7331 + 1423*8192 = 11664547, B = 6718779154, arrivals 193/212. -/
theorem cell12_arrivals :
    iter 193 6718779154 = 1 ∧ iter 212 60469012385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6718779154 ↔ P 60469012385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6718779154 ≠ iter k 60469012385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1423: u = 3235 + 1423*16384 = 23317667, B = 13430976274, arrivals 186/194. -/
theorem cell13_arrivals :
    iter 186 13430976274 = 1 ∧ iter 194 120878786465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13430976274 ↔ P 120878786465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13430976274 = iter 193 120878786465 := by
  decide +kernel
/-- Cell 14 at j = 1423: u = 11427 + 1423*32768 = 46640291, B = 26864807698, arrivals 130/187. -/
theorem cell14_arrivals :
    iter 130 26864807698 = 1 ∧ iter 187 241783269281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26864807698 ↔ P 241783269281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26864807698 ≠ iter k 241783269281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1423: u = 27811 + 1423*131072 = 186543267, B = 107448921874, arrivals 105/159. -/
theorem cell16_arrivals :
    iter 105 107448921874 = 1 ∧ iter 159 967040296865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107448921874 ↔ P 967040296865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 107448921874 = iter 158 967040296865 := by
  decide +kernel
/-- Cell 17 at j = 1423: u = 224419 + 1423*262144 = 373255331, B = 214995070738, arrivals 171/171. -/
theorem cell17_arrivals :
    iter 171 214995070738 = 1 ∧ iter 171 1934955636641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214995070738 ↔ P 1934955636641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 15168107. -/
theorem cell17_meet : iter 55 214995070738 = iter 55 1934955636641 := by
  decide +kernel
/-- Cell 18 at j = 1423: u = 93347 + 1423*524288 = 746155171, B = 429785378578, arrivals 161/161. -/
theorem cell18_arrivals :
    iter 161 429785378578 = 1 ∧ iter 161 3868068407201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429785378578 ↔ P 3868068407201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 12836. -/
theorem cell18_meet : iter 109 429785378578 = iter 109 3868068407201 := by
  decide +kernel
/-- Cell 28 at j = 1423: u = 409824419 + 1423*452984832 = 645007240355, B = 371524170444562, arrivals 196/166. -/
theorem cell28_arrivals :
    iter 196 371524170444562 = 1 ∧ iter 166 3343717534001057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371524170444562 ↔ P 3343717534001057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 2. -/
theorem cell28_meet : iter 195 371524170444562 = iter 195 3343717534001057 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1423: [1, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3279250 ≠ iter k 29513249 ∧
    iter k 1678733074 ≠ iter k 15108597665 ∧
    iter k 6718779154 ≠ iter k 60469012385 ∧
    iter k 26864807698 ≠ iter k 241783269281 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1423
