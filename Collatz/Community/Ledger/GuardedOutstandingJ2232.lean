set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2232.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2232, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2232 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2232.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2232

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










/-- Cell 0 at j = 2232: u = 0 + 2232*2 = 4464, B = 2571346, arrivals 169/85. -/
theorem cell0_arrivals :
    iter 169 2571346 = 1 ∧ iter 85 23142113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2571346 ↔ P 23142113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2571346 = iter 168 23142113 := by
  decide +kernel
/-- Cell 1 at j = 2232: u = 1 + 2232*4 = 8929, B = 5143186, arrivals 54/143. -/
theorem cell1_arrivals :
    iter 54 5143186 = 1 ∧ iter 143 46288673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5143186 ↔ P 46288673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5143186 ≠ iter k 46288673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2232: u = 7 + 2232*8 = 17863, B = 10289170, arrivals 71/152. -/
theorem cell2_arrivals :
    iter 71 10289170 = 1 ∧ iter 152 92602529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10289170 ↔ P 92602529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10289170 ≠ iter k 92602529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2232: u = 11 + 2232*16 = 35723, B = 20576530, arrivals 126/229. -/
theorem cell3_arrivals :
    iter 126 20576530 = 1 ∧ iter 229 185188769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20576530 ↔ P 185188769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20576530 ≠ iter k 185188769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2232: u = 19 + 2232*32 = 71443, B = 41151250, arrivals 89/146. -/
theorem cell4_arrivals :
    iter 89 41151250 = 1 ∧ iter 146 370361249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41151250 ↔ P 370361249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41151250 ≠ iter k 370361249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2232: u = 3 + 2232*64 = 142851, B = 82282258, arrivals 231/155. -/
theorem cell5_arrivals :
    iter 231 82282258 = 1 ∧ iter 155 740540321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82282258 ↔ P 740540321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 230, value 2. -/
theorem cell5_meet : iter 230 82282258 = iter 230 740540321 := by
  decide +kernel
/-- Cell 6 at j = 2232: u = 99 + 2232*128 = 285795, B = 164618002, arrivals 148/129. -/
theorem cell6_arrivals :
    iter 148 164618002 = 1 ∧ iter 129 1481562017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164618002 ↔ P 1481562017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 164618002 ≠ iter k 1481562017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2232: u = 35 + 2232*256 = 571427, B = 329142034, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 329142034 = 1 ∧ iter 157 2962278305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329142034 ↔ P 2962278305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32951369. -/
theorem cell7_meet : iter 16 329142034 = iter 16 2962278305 := by
  decide +kernel
/-- Cell 8 at j = 2232: u = 419 + 2232*512 = 1143203, B = 658485010, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 658485010 = 1 ∧ iter 123 5926365089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658485010 ↔ P 5926365089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 49442141. -/
theorem cell8_meet : iter 18 658485010 = iter 18 5926365089 := by
  decide +kernel
/-- Cell 9 at j = 2232: u = 675 + 2232*1024 = 2286243, B = 1316876050, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1316876050 = 1 ∧ iter 124 11851884449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1316876050 ↔ P 11851884449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 65252. -/
theorem cell9_meet : iter 46 1316876050 = iter 46 11851884449 := by
  decide +kernel
/-- Cell 10 at j = 2232: u = 163 + 2232*2048 = 4571299, B = 2633068306, arrivals 163/190. -/
theorem cell10_arrivals :
    iter 163 2633068306 = 1 ∧ iter 190 23697614753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2633068306 ↔ P 23697614753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2633068306 ≠ iter k 23697614753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2232: u = 1187 + 2232*4096 = 9143459, B = 5266632466, arrivals 134/191. -/
theorem cell11_arrivals :
    iter 134 5266632466 = 1 ∧ iter 191 47399692193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5266632466 ↔ P 47399692193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5266632466 ≠ iter k 47399692193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2232: u = 7331 + 2232*8192 = 18291875, B = 10536120082, arrivals 173/173. -/
theorem cell12_arrivals :
    iter 173 10536120082 = 1 ∧ iter 173 94825080737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10536120082 ↔ P 94825080737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 104, value 125. -/
theorem cell12_meet : iter 104 10536120082 = iter 104 94825080737 := by
  decide +kernel
/-- Cell 13 at j = 2232: u = 3235 + 2232*16384 = 36572323, B = 21065658130, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21065658130 = 1 ∧ iter 163 189590923169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21065658130 ↔ P 189590923169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 112, value 2126. -/
theorem cell13_meet : iter 112 21065658130 = iter 112 189590923169 := by
  decide +kernel
/-- Cell 14 at j = 2232: u = 11427 + 2232*32768 = 73149603, B = 42134171410, arrivals 194/240. -/
theorem cell14_arrivals :
    iter 194 42134171410 = 1 ∧ iter 240 379207542689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42134171410 ↔ P 379207542689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 239, value 2. -/
theorem cell14_meet : iter 239 42134171410 = iter 239 379207542689 := by
  decide +kernel
/-- Cell 16 at j = 2232: u = 27811 + 2232*131072 = 292580515, B = 168526376722, arrivals 166/223. -/
theorem cell16_arrivals :
    iter 166 168526376722 = 1 ∧ iter 223 1516737390497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168526376722 ↔ P 1516737390497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 168526376722 ≠ iter k 1516737390497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2232: u = 224419 + 2232*262144 = 585329827, B = 337149980434, arrivals 197/186. -/
theorem cell17_arrivals :
    iter 197 337149980434 = 1 ∧ iter 186 3034349823905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337149980434 ↔ P 3034349823905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 337149980434 ≠ iter k 3034349823905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2232: u = 93347 + 2232*524288 = 1170304163, B = 674095197970, arrivals 244/168. -/
theorem cell18_arrivals :
    iter 244 674095197970 = 1 ∧ iter 168 6066856781729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674095197970 ↔ P 6066856781729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 674095197970 = iter 243 6066856781729 := by
  decide +kernel
/-- Cell 28 at j = 2232: u = 409824419 + 2232*452984832 = 1011471969443, B = 582607854399250, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 582607854399250 = 1 ∧ iter 249 5243470689593249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582607854399250 ↔ P 5243470689593249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 142, value 87194. -/
theorem cell28_meet : iter 142 582607854399250 = iter 142 5243470689593249 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2232: [1, 2, 3, 4, 6, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5143186 ≠ iter k 46288673 ∧
    iter k 10289170 ≠ iter k 92602529 ∧
    iter k 20576530 ≠ iter k 185188769 ∧
    iter k 41151250 ≠ iter k 370361249 ∧
    iter k 164618002 ≠ iter k 1481562017 ∧
    iter k 2633068306 ≠ iter k 23697614753 ∧
    iter k 5266632466 ≠ iter k 47399692193 ∧
    iter k 168526376722 ≠ iter k 1516737390497 ∧
    iter k 337149980434 ≠ iter k 3034349823905 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2232
