set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1725.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1725, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1725 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1725.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1725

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










/-- Cell 0 at j = 1725: u = 0 + 1725*2 = 3450, B = 1987282, arrivals 48/86. -/
theorem cell0_arrivals :
    iter 48 1987282 = 1 ∧ iter 86 17885537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1987282 ↔ P 17885537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 1987282 = iter 85 17885537 := by
  decide +kernel
/-- Cell 1 at j = 1725: u = 1 + 1725*4 = 6901, B = 3975058, arrivals 84/149. -/
theorem cell1_arrivals :
    iter 84 3975058 = 1 ∧ iter 149 35775521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3975058 ↔ P 35775521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3975058 ≠ iter k 35775521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1725: u = 7 + 1725*8 = 13807, B = 7952914, arrivals 104/88. -/
theorem cell2_arrivals :
    iter 104 7952914 = 1 ∧ iter 88 71576225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7952914 ↔ P 71576225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 7952914 = iter 103 71576225 := by
  decide +kernel
/-- Cell 3 at j = 1725: u = 11 + 1725*16 = 27611, B = 15904018, arrivals 113/97. -/
theorem cell3_arrivals :
    iter 113 15904018 = 1 ∧ iter 97 143136161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15904018 ↔ P 143136161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 112, value 2. -/
theorem cell3_meet : iter 112 15904018 = iter 112 143136161 := by
  decide +kernel
/-- Cell 4 at j = 1725: u = 19 + 1725*32 = 55219, B = 31806226, arrivals 152/152. -/
theorem cell4_arrivals :
    iter 152 31806226 = 1 ∧ iter 152 286256033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31806226 ↔ P 286256033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 318782. -/
theorem cell4_meet : iter 32 31806226 = iter 32 286256033 := by
  decide +kernel
/-- Cell 5 at j = 1725: u = 3 + 1725*64 = 110403, B = 63592210, arrivals 126/164. -/
theorem cell5_arrivals :
    iter 126 63592210 = 1 ∧ iter 164 572329889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63592210 ↔ P 572329889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 63592210 = iter 163 572329889 := by
  decide +kernel
/-- Cell 6 at j = 1725: u = 99 + 1725*128 = 220899, B = 127237906, arrivals 89/116. -/
theorem cell6_arrivals :
    iter 89 127237906 = 1 ∧ iter 116 1145141153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127237906 ↔ P 1145141153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 127237906 ≠ iter k 1145141153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1725: u = 35 + 1725*256 = 441635, B = 254381842, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 254381842 = 1 ∧ iter 90 2289436577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254381842 ↔ P 2289436577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 45, value 25211. -/
theorem cell7_meet : iter 45 254381842 = iter 45 2289436577 := by
  decide +kernel
/-- Cell 8 at j = 1725: u = 419 + 1725*512 = 883619, B = 508964626, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 508964626 = 1 ∧ iter 91 4580681633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508964626 ↔ P 4580681633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 76, value 38. -/
theorem cell8_meet : iter 76 508964626 = iter 76 4580681633 := by
  decide +kernel
/-- Cell 9 at j = 1725: u = 675 + 1725*1024 = 1767075, B = 1017835282, arrivals 157/92. -/
theorem cell9_arrivals :
    iter 157 1017835282 = 1 ∧ iter 92 9160517537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017835282 ↔ P 9160517537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1017835282 ≠ iter k 9160517537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1725: u = 163 + 1725*2048 = 3532963, B = 2034986770, arrivals 93/196. -/
theorem cell10_arrivals :
    iter 93 2034986770 = 1 ∧ iter 196 18314880929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2034986770 ↔ P 18314880929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2034986770 ≠ iter k 18314880929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1725: u = 1187 + 1725*4096 = 7066787, B = 4070469394, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 4070469394 = 1 ∧ iter 197 36634224545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4070469394 ↔ P 36634224545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 137688761. -/
theorem cell11_meet : iter 35 4070469394 = iter 35 36634224545 := by
  decide +kernel
/-- Cell 12 at j = 1725: u = 7331 + 1725*8192 = 14138531, B = 8143793938, arrivals 98/122. -/
theorem cell12_arrivals :
    iter 98 8143793938 = 1 ∧ iter 122 73294145441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8143793938 ↔ P 73294145441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 2. -/
theorem cell12_meet : iter 121 8143793938 = iter 121 73294145441 := by
  decide +kernel
/-- Cell 13 at j = 1725: u = 3235 + 1725*16384 = 28265635, B = 16281005842, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 16281005842 = 1 ∧ iter 126 146529052577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16281005842 ↔ P 146529052577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 58084337. -/
theorem cell13_meet : iter 43 16281005842 = iter 43 146529052577 := by
  decide +kernel
/-- Cell 14 at j = 1725: u = 11427 + 1725*32768 = 56536227, B = 32564866834, arrivals 238/162. -/
theorem cell14_arrivals :
    iter 238 32564866834 = 1 ∧ iter 162 293083801505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32564866834 ↔ P 293083801505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 32564866834 = iter 237 293083801505 := by
  decide +kernel
/-- Cell 16 at j = 1725: u = 27811 + 1725*131072 = 226127011, B = 130249158418, arrivals 175/202. -/
theorem cell16_arrivals :
    iter 175 130249158418 = 1 ∧ iter 202 1172242425761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130249158418 ↔ P 1172242425761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 130249158418 ≠ iter k 1172242425761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1725: u = 224419 + 1725*262144 = 452422819, B = 260595543826, arrivals 165/165. -/
theorem cell17_arrivals :
    iter 165 260595543826 = 1 ∧ iter 165 2345359894433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260595543826 ↔ P 2345359894433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 1973. -/
theorem cell17_meet : iter 130 260595543826 = iter 130 2345359894433 := by
  decide +kernel
/-- Cell 18 at j = 1725: u = 93347 + 1725*524288 = 904490147, B = 520986324754, arrivals 204/296. -/
theorem cell18_arrivals :
    iter 204 520986324754 = 1 ∧ iter 296 4688876922785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520986324754 ↔ P 4688876922785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 295, value 2. -/
theorem cell18_meet : iter 295 520986324754 = iter 295 4688876922785 := by
  decide +kernel
/-- Cell 28 at j = 1725: u = 409824419 + 1725*452984832 = 781808659619, B = 450321787940626, arrivals 109/274. -/
theorem cell28_arrivals :
    iter 109 450321787940626 = 1 ∧ iter 274 4052896091465633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450321787940626 ↔ P 4052896091465633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 450321787940626 ≠ iter k 4052896091465633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1725: [1, 6, 9, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3975058 ≠ iter k 35775521 ∧
    iter k 127237906 ≠ iter k 1145141153 ∧
    iter k 1017835282 ≠ iter k 9160517537 ∧
    iter k 2034986770 ≠ iter k 18314880929 ∧
    iter k 130249158418 ≠ iter k 1172242425761 ∧
    iter k 450321787940626 ≠ iter k 4052896091465633 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1725
