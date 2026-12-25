set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1798.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1798, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1798 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1798.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1798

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










/-- Cell 0 at j = 1798: u = 0 + 1798*2 = 3596, B = 2071378, arrivals 129/194. -/
theorem cell0_arrivals :
    iter 129 2071378 = 1 ∧ iter 194 18642401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2071378 ↔ P 18642401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2071378 ≠ iter k 18642401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1798: u = 1 + 1798*4 = 7193, B = 4143250, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4143250 = 1 ∧ iter 92 37289249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4143250 ↔ P 37289249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 262487. -/
theorem cell1_meet : iter 23 4143250 = iter 23 37289249 := by
  decide +kernel
/-- Cell 2 at j = 1798: u = 7 + 1798*8 = 14391, B = 8289298, arrivals 93/191. -/
theorem cell2_arrivals :
    iter 93 8289298 = 1 ∧ iter 191 74603681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8289298 ↔ P 74603681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 190, value 2. -/
theorem cell2_meet : iter 190 8289298 = iter 190 74603681 := by
  decide +kernel
/-- Cell 3 at j = 1798: u = 11 + 1798*16 = 28779, B = 16576786, arrivals 178/178. -/
theorem cell3_arrivals :
    iter 178 16576786 = 1 ∧ iter 178 149191073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16576786 ↔ P 149191073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 84206. -/
theorem cell3_meet : iter 52 16576786 = iter 52 149191073 := by
  decide +kernel
/-- Cell 4 at j = 1798: u = 19 + 1798*32 = 57555, B = 33151762, arrivals 87/171. -/
theorem cell4_arrivals :
    iter 87 33151762 = 1 ∧ iter 171 298365857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33151762 ↔ P 298365857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 33151762 = iter 170 298365857 := by
  decide +kernel
/-- Cell 5 at j = 1798: u = 3 + 1798*64 = 115075, B = 66283282, arrivals 172/172. -/
theorem cell5_arrivals :
    iter 172 66283282 = 1 ∧ iter 172 596549537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66283282 ↔ P 596549537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 177356. -/
theorem cell5_meet : iter 45 66283282 = iter 45 596549537 := by
  decide +kernel
/-- Cell 6 at j = 1798: u = 99 + 1798*128 = 230243, B = 132620050, arrivals 181/181. -/
theorem cell6_arrivals :
    iter 181 132620050 = 1 ∧ iter 181 1193580449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132620050 ↔ P 1193580449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 6662. -/
theorem cell6_meet : iter 65 132620050 = iter 65 1193580449 := by
  decide +kernel
/-- Cell 7 at j = 1798: u = 35 + 1798*256 = 460323, B = 265146130, arrivals 98/174. -/
theorem cell7_arrivals :
    iter 98 265146130 = 1 ∧ iter 174 2386315169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265146130 ↔ P 2386315169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 173, value 2. -/
theorem cell7_meet : iter 173 265146130 = iter 173 2386315169 := by
  decide +kernel
/-- Cell 8 at j = 1798: u = 419 + 1798*512 = 920995, B = 530493202, arrivals 91/137. -/
theorem cell8_arrivals :
    iter 91 530493202 = 1 ∧ iter 137 4774438817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530493202 ↔ P 4774438817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2. -/
theorem cell8_meet : iter 136 530493202 = iter 136 4774438817 := by
  decide +kernel
/-- Cell 9 at j = 1798: u = 675 + 1798*1024 = 1841827, B = 1060892434, arrivals 100/241. -/
theorem cell9_arrivals :
    iter 100 1060892434 = 1 ∧ iter 241 9548031905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060892434 ↔ P 9548031905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1060892434 ≠ iter k 9548031905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1798: u = 163 + 1798*2048 = 3682467, B = 2121101074, arrivals 139/242. -/
theorem cell10_arrivals :
    iter 139 2121101074 = 1 ∧ iter 242 19089909665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2121101074 ↔ P 19089909665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2121101074 ≠ iter k 19089909665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1798: u = 1187 + 1798*4096 = 7365795, B = 4242698002, arrivals 224/121. -/
theorem cell11_arrivals :
    iter 224 4242698002 = 1 ∧ iter 121 38184282017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4242698002 ↔ P 38184282017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4242698002 ≠ iter k 38184282017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1798: u = 7331 + 1798*8192 = 14736547, B = 8488251154, arrivals 187/201. -/
theorem cell12_arrivals :
    iter 187 8488251154 = 1 ∧ iter 201 76394260385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8488251154 ↔ P 76394260385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 8488251154 = iter 200 76394260385 := by
  decide +kernel
/-- Cell 13 at j = 1798: u = 3235 + 1798*16384 = 29461667, B = 16969920274, arrivals 150/226. -/
theorem cell13_arrivals :
    iter 150 16969920274 = 1 ∧ iter 226 152729282465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16969920274 ↔ P 152729282465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 225, value 2. -/
theorem cell13_meet : iter 225 16969920274 = iter 225 152729282465 := by
  decide +kernel
/-- Cell 14 at j = 1798: u = 11427 + 1798*32768 = 58928291, B = 33942695698, arrivals 181/246. -/
theorem cell14_arrivals :
    iter 181 33942695698 = 1 ∧ iter 246 305484261281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33942695698 ↔ P 305484261281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33942695698 ≠ iter k 305484261281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1798: u = 27811 + 1798*131072 = 235695267, B = 135760473874, arrivals 183/153. -/
theorem cell16_arrivals :
    iter 183 135760473874 = 1 ∧ iter 153 1221844264865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135760473874 ↔ P 1221844264865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 135760473874 = iter 182 1221844264865 := by
  decide +kernel
/-- Cell 17 at j = 1798: u = 224419 + 1798*262144 = 471559331, B = 271618174738, arrivals 146/222. -/
theorem cell17_arrivals :
    iter 146 271618174738 = 1 ∧ iter 222 2444563572641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271618174738 ↔ P 2444563572641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 271618174738 = iter 221 2444563572641 := by
  decide +kernel
/-- Cell 18 at j = 1798: u = 93347 + 1798*524288 = 942763171, B = 543031586578, arrivals 185/250. -/
theorem cell18_arrivals :
    iter 185 543031586578 = 1 ∧ iter 250 4887284279201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543031586578 ↔ P 4887284279201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 543031586578 ≠ iter k 4887284279201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1798: u = 409824419 + 1798*452984832 = 814876552355, B = 469368894156562, arrivals 301/212. -/
theorem cell28_arrivals :
    iter 301 469368894156562 = 1 ∧ iter 212 4224320047409057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469368894156562 ↔ P 4224320047409057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 469368894156562 ≠ iter k 4224320047409057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1798: [0, 9, 10, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2071378 ≠ iter k 18642401 ∧
    iter k 1060892434 ≠ iter k 9548031905 ∧
    iter k 2121101074 ≠ iter k 19089909665 ∧
    iter k 4242698002 ≠ iter k 38184282017 ∧
    iter k 33942695698 ≠ iter k 305484261281 ∧
    iter k 543031586578 ≠ iter k 4887284279201 ∧
    iter k 469368894156562 ≠ iter k 4224320047409057 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1798
