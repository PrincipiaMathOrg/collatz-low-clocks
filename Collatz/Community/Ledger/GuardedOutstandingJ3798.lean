set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3798.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3798, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3798 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3798.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3798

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










/-- Cell 0 at j = 3798: u = 0 + 3798*2 = 7596, B = 4375378, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4375378 = 1 ∧ iter 130 39378401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4375378 ↔ P 39378401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 98669. -/
theorem cell0_meet : iter 34 4375378 = iter 34 39378401 := by
  decide +kernel
/-- Cell 1 at j = 3798: u = 1 + 3798*4 = 15193, B = 8751250, arrivals 215/120. -/
theorem cell1_arrivals :
    iter 215 8751250 = 1 ∧ iter 120 78761249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8751250 ↔ P 78761249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8751250 ≠ iter k 78761249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3798: u = 7 + 3798*8 = 30391, B = 17505298, arrivals 121/159. -/
theorem cell2_arrivals :
    iter 121 17505298 = 1 ∧ iter 159 157547681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17505298 ↔ P 157547681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17505298 = iter 158 157547681 := by
  decide +kernel
/-- Cell 3 at j = 3798: u = 11 + 3798*16 = 60779, B = 35008786, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 35008786 = 1 ∧ iter 160 315079073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35008786 ↔ P 315079073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 182. -/
theorem cell3_meet : iter 100 35008786 = iter 100 315079073 := by
  decide +kernel
/-- Cell 4 at j = 3798: u = 19 + 3798*32 = 121555, B = 70015762, arrivals 161/188. -/
theorem cell4_arrivals :
    iter 161 70015762 = 1 ∧ iter 188 630141857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70015762 ↔ P 630141857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70015762 ≠ iter k 630141857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3798: u = 3 + 3798*64 = 243075, B = 140011282, arrivals 124/143. -/
theorem cell5_arrivals :
    iter 124 140011282 = 1 ∧ iter 143 1260101537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140011282 ↔ P 1260101537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140011282 ≠ iter k 1260101537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3798: u = 99 + 3798*128 = 486243, B = 280076050, arrivals 136/171. -/
theorem cell6_arrivals :
    iter 136 280076050 = 1 ∧ iter 171 2520684449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280076050 ↔ P 2520684449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 280076050 ≠ iter k 2520684449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3798: u = 35 + 3798*256 = 972323, B = 560058130, arrivals 153/121. -/
theorem cell7_arrivals :
    iter 153 560058130 = 1 ∧ iter 121 5040523169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560058130 ↔ P 5040523169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 560058130 = iter 152 5040523169 := by
  decide +kernel
/-- Cell 8 at j = 3798: u = 419 + 3798*512 = 1944995, B = 1120317202, arrivals 138/165. -/
theorem cell8_arrivals :
    iter 138 1120317202 = 1 ∧ iter 165 10082854817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120317202 ↔ P 10082854817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1120317202 ≠ iter k 10082854817 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3798: u = 675 + 3798*1024 = 3889827, B = 2240540434, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2240540434 = 1 ∧ iter 139 20164863905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2240540434 ↔ P 20164863905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 15986765. -/
theorem cell9_meet : iter 42 2240540434 = iter 42 20164863905 := by
  decide +kernel
/-- Cell 10 at j = 3798: u = 163 + 3798*2048 = 7778467, B = 4480397074, arrivals 75/159. -/
theorem cell10_arrivals :
    iter 75 4480397074 = 1 ∧ iter 159 40323573665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4480397074 ↔ P 40323573665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4480397074 = iter 158 40323573665 := by
  decide +kernel
/-- Cell 11 at j = 3798: u = 1187 + 3798*4096 = 15557795, B = 8961290002, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8961290002 = 1 ∧ iter 187 80651610017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8961290002 ↔ P 80651610017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 170508908. -/
theorem cell11_meet : iter 39 8961290002 = iter 39 80651610017 := by
  decide +kernel
/-- Cell 12 at j = 3798: u = 7331 + 3798*8192 = 31120547, B = 17925435154, arrivals 112/196. -/
theorem cell12_arrivals :
    iter 112 17925435154 = 1 ∧ iter 196 161328916385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17925435154 ↔ P 161328916385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17925435154 = iter 195 161328916385 := by
  decide +kernel
/-- Cell 13 at j = 3798: u = 3235 + 3798*16384 = 62229667, B = 35844288274, arrivals 216/197. -/
theorem cell13_arrivals :
    iter 216 35844288274 = 1 ∧ iter 197 322598594465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35844288274 ↔ P 322598594465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35844288274 ≠ iter k 322598594465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3798: u = 11427 + 3798*32768 = 124464291, B = 71691431698, arrivals 128/179. -/
theorem cell14_arrivals :
    iter 128 71691431698 = 1 ∧ iter 179 645222885281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71691431698 ↔ P 645222885281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71691431698 ≠ iter k 645222885281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3798: u = 27811 + 3798*131072 = 497839267, B = 286755417874, arrivals 116/130. -/
theorem cell16_arrivals :
    iter 116 286755417874 = 1 ∧ iter 130 2580798760865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286755417874 ↔ P 2580798760865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 286755417874 = iter 129 2580798760865 := by
  decide +kernel
/-- Cell 17 at j = 3798: u = 224419 + 3798*262144 = 995847331, B = 573608062738, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 573608062738 = 1 ∧ iter 201 5162472564641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573608062738 ↔ P 5162472564641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 96, value 192503. -/
theorem cell17_meet : iter 96 573608062738 = iter 96 5162472564641 := by
  decide +kernel
/-- Cell 18 at j = 3798: u = 93347 + 3798*524288 = 1991339171, B = 1147011362578, arrivals 118/183. -/
theorem cell18_arrivals :
    iter 118 1147011362578 = 1 ∧ iter 183 10323102263201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147011362578 ↔ P 10323102263201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1147011362578 ≠ iter k 10323102263201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3798: u = 409824419 + 3798*452984832 = 1720846216355, B = 991207420620562, arrivals 207/169. -/
theorem cell28_arrivals :
    iter 207 991207420620562 = 1 ∧ iter 169 8920866785585057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991207420620562 ↔ P 8920866785585057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 991207420620562 = iter 206 8920866785585057 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3798: [1, 4, 5, 6, 8, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8751250 ≠ iter k 78761249 ∧
    iter k 70015762 ≠ iter k 630141857 ∧
    iter k 140011282 ≠ iter k 1260101537 ∧
    iter k 280076050 ≠ iter k 2520684449 ∧
    iter k 1120317202 ≠ iter k 10082854817 ∧
    iter k 35844288274 ≠ iter k 322598594465 ∧
    iter k 71691431698 ≠ iter k 645222885281 ∧
    iter k 1147011362578 ≠ iter k 10323102263201 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3798
