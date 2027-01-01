set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2023.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2023, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2023 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2023.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2023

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










/-- Cell 0 at j = 2023: u = 0 + 2023*2 = 4046, B = 2330578, arrivals 88/88. -/
theorem cell0_arrivals :
    iter 88 2330578 = 1 ∧ iter 88 20975201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2330578 ↔ P 20975201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 349982. -/
theorem cell0_meet : iter 17 2330578 = iter 17 20975201 := by
  decide +kernel
/-- Cell 1 at j = 2023: u = 1 + 2023*4 = 8093, B = 4661650, arrivals 127/173. -/
theorem cell1_arrivals :
    iter 127 4661650 = 1 ∧ iter 173 41954849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4661650 ↔ P 41954849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 4661650 = iter 172 41954849 := by
  decide +kernel
/-- Cell 2 at j = 2023: u = 7 + 2023*8 = 16191, B = 9326098, arrivals 166/71. -/
theorem cell2_arrivals :
    iter 166 9326098 = 1 ∧ iter 71 83934881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9326098 ↔ P 83934881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9326098 ≠ iter k 83934881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2023: u = 11 + 2023*16 = 32379, B = 18650386, arrivals 91/105. -/
theorem cell3_arrivals :
    iter 91 18650386 = 1 ∧ iter 105 167853473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18650386 ↔ P 167853473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 18650386 = iter 104 167853473 := by
  decide +kernel
/-- Cell 4 at j = 2023: u = 19 + 2023*32 = 64755, B = 37298962, arrivals 130/106. -/
theorem cell4_arrivals :
    iter 130 37298962 = 1 ∧ iter 106 335690657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37298962 ↔ P 335690657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 37298962 = iter 129 335690657 := by
  decide +kernel
/-- Cell 5 at j = 2023: u = 3 + 2023*64 = 129475, B = 74577682, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 74577682 = 1 ∧ iter 169 671199137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74577682 ↔ P 671199137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 3409472. -/
theorem cell5_meet : iter 52 74577682 = iter 52 671199137 := by
  decide +kernel
/-- Cell 6 at j = 2023: u = 99 + 2023*128 = 259043, B = 149208850, arrivals 86/94. -/
theorem cell6_arrivals :
    iter 86 149208850 = 1 ∧ iter 94 1342879649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149208850 ↔ P 1342879649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 2. -/
theorem cell6_meet : iter 93 149208850 = iter 93 1342879649 := by
  decide +kernel
/-- Cell 7 at j = 2023: u = 35 + 2023*256 = 517923, B = 298323730, arrivals 217/171. -/
theorem cell7_arrivals :
    iter 217 298323730 = 1 ∧ iter 171 2684913569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298323730 ↔ P 2684913569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 216, value 2. -/
theorem cell7_meet : iter 216 298323730 = iter 216 2684913569 := by
  decide +kernel
/-- Cell 8 at j = 2023: u = 419 + 2023*512 = 1036195, B = 596848402, arrivals 88/199. -/
theorem cell8_arrivals :
    iter 88 596848402 = 1 ∧ iter 199 5371635617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596848402 ↔ P 5371635617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 596848402 ≠ iter k 5371635617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2023: u = 675 + 2023*1024 = 2072227, B = 1193602834, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1193602834 = 1 ∧ iter 111 10742425505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193602834 ↔ P 10742425505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 4502. -/
theorem cell9_meet : iter 83 1193602834 = iter 83 10742425505 := by
  decide +kernel
/-- Cell 10 at j = 2023: u = 163 + 2023*2048 = 4143267, B = 2386521874, arrivals 220/174. -/
theorem cell10_arrivals :
    iter 220 2386521874 = 1 ∧ iter 174 21478696865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2386521874 ↔ P 21478696865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 219, value 2. -/
theorem cell10_meet : iter 219 2386521874 = iter 219 21478696865 := by
  decide +kernel
/-- Cell 11 at j = 2023: u = 1187 + 2023*4096 = 8287395, B = 4773539602, arrivals 118/267. -/
theorem cell11_arrivals :
    iter 118 4773539602 = 1 ∧ iter 267 42961856417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4773539602 ↔ P 42961856417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4773539602 ≠ iter k 42961856417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2023: u = 7331 + 2023*8192 = 16579747, B = 9549934354, arrivals 203/176. -/
theorem cell12_arrivals :
    iter 203 9549934354 = 1 ∧ iter 176 85949409185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9549934354 ↔ P 85949409185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9549934354 ≠ iter k 85949409185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2023: u = 3235 + 2023*16384 = 33148067, B = 19093286674, arrivals 204/204. -/
theorem cell13_arrivals :
    iter 204 19093286674 = 1 ∧ iter 204 171839580065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19093286674 ↔ P 171839580065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 682715. -/
theorem cell13_meet : iter 75 19093286674 = iter 75 171839580065 := by
  decide +kernel
/-- Cell 14 at j = 2023: u = 11427 + 2023*32768 = 66301091, B = 38189428498, arrivals 116/243. -/
theorem cell14_arrivals :
    iter 116 38189428498 = 1 ∧ iter 243 343704856481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38189428498 ↔ P 343704856481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38189428498 ≠ iter k 343704856481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2023: u = 27811 + 2023*131072 = 265186467, B = 152747405074, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 152747405074 = 1 ∧ iter 226 1374726645665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152747405074 ↔ P 1374726645665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 35881067. -/
theorem cell16_meet : iter 39 152747405074 = iter 39 1374726645665 := by
  decide +kernel
/-- Cell 17 at j = 2023: u = 224419 + 2023*262144 = 530541731, B = 305592037138, arrivals 124/181. -/
theorem cell17_arrivals :
    iter 124 305592037138 = 1 ∧ iter 181 2750328334241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305592037138 ↔ P 2750328334241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 305592037138 ≠ iter k 2750328334241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2023: u = 93347 + 2023*524288 = 1060727971, B = 610979311378, arrivals 228/136. -/
theorem cell18_arrivals :
    iter 228 610979311378 = 1 ∧ iter 136 5498813802401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610979311378 ↔ P 5498813802401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 610979311378 = iter 227 5498813802401 := by
  decide +kernel
/-- Cell 28 at j = 2023: u = 409824419 + 2023*452984832 = 916798139555, B = 528075728383762, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 528075728383762 = 1 ∧ iter 209 4752681555453857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528075728383762 ↔ P 4752681555453857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 349671674. -/
theorem cell28_meet : iter 76 528075728383762 = iter 76 4752681555453857 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2023: [2, 8, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9326098 ≠ iter k 83934881 ∧
    iter k 596848402 ≠ iter k 5371635617 ∧
    iter k 4773539602 ≠ iter k 42961856417 ∧
    iter k 9549934354 ≠ iter k 85949409185 ∧
    iter k 38189428498 ≠ iter k 343704856481 ∧
    iter k 305592037138 ≠ iter k 2750328334241 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2023
