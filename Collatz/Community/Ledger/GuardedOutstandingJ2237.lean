set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2237.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2237, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2237 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2237.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2237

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










/-- Cell 0 at j = 2237: u = 0 + 2237*2 = 4474, B = 2577106, arrivals 85/123. -/
theorem cell0_arrivals :
    iter 85 2577106 = 1 ∧ iter 123 23193953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2577106 ↔ P 23193953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2577106 = iter 122 23193953 := by
  decide +kernel
/-- Cell 1 at j = 2237: u = 1 + 2237*4 = 8949, B = 5154706, arrivals 143/143. -/
theorem cell1_arrivals :
    iter 143 5154706 = 1 ∧ iter 143 46392353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5154706 ↔ P 46392353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 389. -/
theorem cell1_meet : iter 66 5154706 = iter 66 46392353 := by
  decide +kernel
/-- Cell 2 at j = 2237: u = 7 + 2237*8 = 17903, B = 10312210, arrivals 125/190. -/
theorem cell2_arrivals :
    iter 125 10312210 = 1 ∧ iter 190 92809889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10312210 ↔ P 92809889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10312210 ≠ iter k 92809889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2237: u = 11 + 2237*16 = 35803, B = 20622610, arrivals 118/129. -/
theorem cell3_arrivals :
    iter 118 20622610 = 1 ∧ iter 129 185603489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20622610 ↔ P 185603489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20622610 ≠ iter k 185603489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2237: u = 19 + 2237*32 = 71603, B = 41243410, arrivals 146/108. -/
theorem cell4_arrivals :
    iter 146 41243410 = 1 ∧ iter 108 371190689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41243410 ↔ P 371190689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 41243410 = iter 145 371190689 := by
  decide +kernel
/-- Cell 5 at j = 2237: u = 3 + 2237*64 = 143171, B = 82466578, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 82466578 = 1 ∧ iter 128 742199201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82466578 ↔ P 742199201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 1262. -/
theorem cell5_meet : iter 100 82466578 = iter 100 742199201 := by
  decide +kernel
/-- Cell 6 at j = 2237: u = 99 + 2237*128 = 286435, B = 164986642, arrivals 140/110. -/
theorem cell6_arrivals :
    iter 140 164986642 = 1 ∧ iter 110 1484879777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164986642 ↔ P 1484879777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 164986642 = iter 139 1484879777 := by
  decide +kernel
/-- Cell 7 at j = 2237: u = 35 + 2237*256 = 572707, B = 329879314, arrivals 149/233. -/
theorem cell7_arrivals :
    iter 149 329879314 = 1 ∧ iter 233 2968913825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329879314 ↔ P 2968913825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 232, value 2. -/
theorem cell7_meet : iter 232 329879314 = iter 232 2968913825 := by
  decide +kernel
/-- Cell 8 at j = 2237: u = 419 + 2237*512 = 1145763, B = 659959570, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 659959570 = 1 ∧ iter 112 5939636129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659959570 ↔ P 5939636129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 3919709. -/
theorem cell8_meet : iter 28 659959570 = iter 28 5939636129 := by
  decide +kernel
/-- Cell 9 at j = 2237: u = 675 + 2237*1024 = 2291363, B = 1319825170, arrivals 135/124. -/
theorem cell9_arrivals :
    iter 135 1319825170 = 1 ∧ iter 124 11878426529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1319825170 ↔ P 11878426529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1319825170 ≠ iter k 11878426529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2237: u = 163 + 2237*2048 = 4581539, B = 2638966546, arrivals 114/152. -/
theorem cell10_arrivals :
    iter 114 2638966546 = 1 ∧ iter 152 23750698913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2638966546 ↔ P 23750698913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2638966546 = iter 151 23750698913 := by
  decide +kernel
/-- Cell 11 at j = 2237: u = 1187 + 2237*4096 = 9163939, B = 5278428946, arrivals 210/153. -/
theorem cell11_arrivals :
    iter 210 5278428946 = 1 ∧ iter 153 47505860513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5278428946 ↔ P 47505860513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5278428946 ≠ iter k 47505860513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2237: u = 7331 + 2237*8192 = 18332835, B = 10559713042, arrivals 173/211. -/
theorem cell12_arrivals :
    iter 173 10559713042 = 1 ∧ iter 211 95037417377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10559713042 ↔ P 95037417377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 10559713042 = iter 210 95037417377 := by
  decide +kernel
/-- Cell 13 at j = 2237: u = 3235 + 2237*16384 = 36654243, B = 21112844050, arrivals 239/239. -/
theorem cell13_arrivals :
    iter 239 21112844050 = 1 ∧ iter 239 190015596449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21112844050 ↔ P 190015596449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 6515209505. -/
theorem cell13_meet : iter 54 21112844050 = iter 54 190015596449 := by
  decide +kernel
/-- Cell 14 at j = 2237: u = 11427 + 2237*32768 = 73313443, B = 42228543250, arrivals 167/213. -/
theorem cell14_arrivals :
    iter 167 42228543250 = 1 ∧ iter 213 380056889249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42228543250 ↔ P 380056889249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 42228543250 = iter 212 380056889249 := by
  decide +kernel
/-- Cell 16 at j = 2237: u = 27811 + 2237*131072 = 293235875, B = 168903864082, arrivals 120/250. -/
theorem cell16_arrivals :
    iter 120 168903864082 = 1 ∧ iter 250 1520134776737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168903864082 ↔ P 1520134776737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 249, value 2. -/
theorem cell16_meet : iter 249 168903864082 = iter 249 1520134776737 := by
  decide +kernel
/-- Cell 17 at j = 2237: u = 224419 + 2237*262144 = 586640547, B = 337904955154, arrivals 121/140. -/
theorem cell17_arrivals :
    iter 121 337904955154 = 1 ∧ iter 140 3041144596385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337904955154 ↔ P 3041144596385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 337904955154 ≠ iter k 3041144596385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2237: u = 93347 + 2237*524288 = 1172925603, B = 675605147410, arrivals 141/168. -/
theorem cell18_arrivals :
    iter 141 675605147410 = 1 ∧ iter 168 6080446326689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675605147410 ↔ P 6080446326689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 675605147410 ≠ iter k 6080446326689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2237: u = 409824419 + 2237*452984832 = 1013736893603, B = 583912450715410, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 583912450715410 = 1 ∧ iter 184 5255212056438689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583912450715410 ↔ P 5255212056438689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 1205540453. -/
theorem cell28_meet : iter 49 583912450715410 = iter 49 5255212056438689 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2237: [2, 3, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10312210 ≠ iter k 92809889 ∧
    iter k 20622610 ≠ iter k 185603489 ∧
    iter k 1319825170 ≠ iter k 11878426529 ∧
    iter k 5278428946 ≠ iter k 47505860513 ∧
    iter k 337904955154 ≠ iter k 3041144596385 ∧
    iter k 675605147410 ≠ iter k 6080446326689 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2237
