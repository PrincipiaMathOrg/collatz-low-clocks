set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3773.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3773, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3773 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3773.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3773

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










/-- Cell 0 at j = 3773: u = 0 + 3773*2 = 7546, B = 4346578, arrivals 73/157. -/
theorem cell0_arrivals :
    iter 73 4346578 = 1 ∧ iter 157 39119201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4346578 ↔ P 39119201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4346578 = iter 156 39119201 := by
  decide +kernel
/-- Cell 1 at j = 3773: u = 1 + 3773*4 = 15093, B = 8693650, arrivals 101/158. -/
theorem cell1_arrivals :
    iter 101 8693650 = 1 ∧ iter 158 78242849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8693650 ↔ P 78242849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8693650 ≠ iter k 78242849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3773: u = 7 + 3773*8 = 30191, B = 17390098, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 17390098 = 1 ∧ iter 121 156510881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17390098 ↔ P 156510881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 200. -/
theorem cell2_meet : iter 102 17390098 = iter 102 156510881 := by
  decide +kernel
/-- Cell 3 at j = 3773: u = 11 + 3773*16 = 60379, B = 34778386, arrivals 122/103. -/
theorem cell3_arrivals :
    iter 122 34778386 = 1 ∧ iter 103 313005473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34778386 ↔ P 313005473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34778386 ≠ iter k 313005473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3773: u = 19 + 3773*32 = 120755, B = 69554962, arrivals 104/161. -/
theorem cell4_arrivals :
    iter 104 69554962 = 1 ∧ iter 161 625994657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69554962 ↔ P 625994657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69554962 ≠ iter k 625994657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3773: u = 3 + 3773*64 = 241475, B = 139089682, arrivals 154/151. -/
theorem cell5_arrivals :
    iter 154 139089682 = 1 ∧ iter 151 1251807137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139089682 ↔ P 1251807137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 139089682 ≠ iter k 1251807137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3773: u = 99 + 3773*128 = 483043, B = 278232850, arrivals 163/228. -/
theorem cell6_arrivals :
    iter 163 278232850 = 1 ∧ iter 228 2504095649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278232850 ↔ P 2504095649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278232850 ≠ iter k 2504095649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3773: u = 35 + 3773*256 = 965923, B = 556371730, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 556371730 = 1 ∧ iter 88 5007345569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556371730 ↔ P 5007345569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 1239176. -/
theorem cell7_meet : iter 31 556371730 = iter 31 5007345569 := by
  decide +kernel
/-- Cell 8 at j = 3773: u = 419 + 3773*512 = 1932195, B = 1112944402, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1112944402 = 1 ∧ iter 127 10016499617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112944402 ↔ P 10016499617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 1181. -/
theorem cell8_meet : iter 88 1112944402 = iter 88 10016499617 := by
  decide +kernel
/-- Cell 9 at j = 3773: u = 675 + 3773*1024 = 3864227, B = 2225794834, arrivals 166/147. -/
theorem cell9_arrivals :
    iter 166 2225794834 = 1 ∧ iter 147 20032153505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2225794834 ↔ P 20032153505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2225794834 ≠ iter k 20032153505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3773: u = 163 + 3773*2048 = 7727267, B = 4450905874, arrivals 140/129. -/
theorem cell10_arrivals :
    iter 140 4450905874 = 1 ∧ iter 129 40058152865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4450905874 ↔ P 40058152865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4450905874 ≠ iter k 40058152865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3773: u = 1187 + 3773*4096 = 15455395, B = 8902307602, arrivals 160/168. -/
theorem cell11_arrivals :
    iter 160 8902307602 = 1 ∧ iter 168 80120768417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8902307602 ↔ P 80120768417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8902307602 = iter 167 80120768417 := by
  decide +kernel
/-- Cell 12 at j = 3773: u = 7331 + 3773*8192 = 30915747, B = 17807470354, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 17807470354 = 1 ∧ iter 188 160267233185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17807470354 ↔ P 160267233185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17807470354 ≠ iter k 160267233185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3773: u = 3235 + 3773*16384 = 61820067, B = 35608358674, arrivals 162/159. -/
theorem cell13_arrivals :
    iter 162 35608358674 = 1 ∧ iter 159 320475228065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35608358674 ↔ P 320475228065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35608358674 ≠ iter k 320475228065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3773: u = 11427 + 3773*32768 = 123645091, B = 71219572498, arrivals 171/179. -/
theorem cell14_arrivals :
    iter 171 71219572498 = 1 ∧ iter 179 640976152481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71219572498 ↔ P 640976152481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 71219572498 = iter 178 640976152481 := by
  decide +kernel
/-- Cell 16 at j = 3773: u = 27811 + 3773*131072 = 494562467, B = 284867981074, arrivals 135/238. -/
theorem cell16_arrivals :
    iter 135 284867981074 = 1 ∧ iter 238 2563811829665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284867981074 ↔ P 2563811829665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 284867981074 ≠ iter k 2563811829665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3773: u = 224419 + 3773*262144 = 989293731, B = 569833189138, arrivals 136/182. -/
theorem cell17_arrivals :
    iter 136 569833189138 = 1 ∧ iter 182 5128498702241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569833189138 ↔ P 5128498702241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 569833189138 = iter 181 5128498702241 := by
  decide +kernel
/-- Cell 18 at j = 3773: u = 93347 + 3773*524288 = 1978231971, B = 1139461615378, arrivals 137/183. -/
theorem cell18_arrivals :
    iter 137 1139461615378 = 1 ∧ iter 183 10255154538401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139461615378 ↔ P 10255154538401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1139461615378 = iter 182 10255154538401 := by
  decide +kernel
/-- Cell 28 at j = 3773: u = 409824419 + 3773*452984832 = 1709521595555, B = 984684439039762, arrivals 180/340. -/
theorem cell28_arrivals :
    iter 180 984684439039762 = 1 ∧ iter 340 8862159951357857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984684439039762 ↔ P 8862159951357857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 339, value 2. -/
theorem cell28_meet : iter 339 984684439039762 = iter 339 8862159951357857 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3773: [1, 3, 4, 5, 6, 9, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8693650 ≠ iter k 78242849 ∧
    iter k 34778386 ≠ iter k 313005473 ∧
    iter k 69554962 ≠ iter k 625994657 ∧
    iter k 139089682 ≠ iter k 1251807137 ∧
    iter k 278232850 ≠ iter k 2504095649 ∧
    iter k 2225794834 ≠ iter k 20032153505 ∧
    iter k 4450905874 ≠ iter k 40058152865 ∧
    iter k 17807470354 ≠ iter k 160267233185 ∧
    iter k 35608358674 ≠ iter k 320475228065 ∧
    iter k 284867981074 ≠ iter k 2563811829665 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3773
