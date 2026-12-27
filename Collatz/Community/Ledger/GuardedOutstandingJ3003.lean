set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3003.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3003, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3003 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3003.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3003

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










/-- Cell 0 at j = 3003: u = 0 + 3003*2 = 6006, B = 3459538, arrivals 68/136. -/
theorem cell0_arrivals :
    iter 68 3459538 = 1 ∧ iter 136 31135841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3459538 ↔ P 31135841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3459538 = iter 135 31135841 := by
  decide +kernel
/-- Cell 1 at j = 3003: u = 1 + 3003*4 = 12013, B = 6919570, arrivals 69/121. -/
theorem cell1_arrivals :
    iter 69 6919570 = 1 ∧ iter 121 62276129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6919570 ↔ P 62276129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 6919570 = iter 120 62276129 := by
  decide +kernel
/-- Cell 2 at j = 3003: u = 7 + 3003*8 = 24031, B = 13841938, arrivals 211/127. -/
theorem cell2_arrivals :
    iter 211 13841938 = 1 ∧ iter 127 124577441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13841938 ↔ P 124577441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 210, value 2. -/
theorem cell2_meet : iter 210 13841938 = iter 210 124577441 := by
  decide +kernel
/-- Cell 3 at j = 3003: u = 11 + 3003*16 = 48059, B = 27682066, arrivals 123/139. -/
theorem cell3_arrivals :
    iter 123 27682066 = 1 ∧ iter 139 249138593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27682066 ↔ P 249138593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 27682066 = iter 138 249138593 := by
  decide +kernel
/-- Cell 4 at j = 3003: u = 19 + 3003*32 = 96115, B = 55362322, arrivals 83/124. -/
theorem cell4_arrivals :
    iter 83 55362322 = 1 ∧ iter 124 498260897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55362322 ↔ P 498260897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55362322 ≠ iter k 498260897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3003: u = 3 + 3003*64 = 192195, B = 110704402, arrivals 122/214. -/
theorem cell5_arrivals :
    iter 122 110704402 = 1 ∧ iter 214 996339617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110704402 ↔ P 996339617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 110704402 = iter 213 996339617 := by
  decide +kernel
/-- Cell 6 at j = 3003: u = 99 + 3003*128 = 384483, B = 221462290, arrivals 142/85. -/
theorem cell6_arrivals :
    iter 142 221462290 = 1 ∧ iter 85 1993160609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221462290 ↔ P 1993160609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 221462290 ≠ iter k 1993160609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3003: u = 35 + 3003*256 = 768803, B = 442830610, arrivals 170/151. -/
theorem cell7_arrivals :
    iter 170 442830610 = 1 ∧ iter 151 3985475489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442830610 ↔ P 3985475489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 442830610 ≠ iter k 3985475489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3003: u = 419 + 3003*512 = 1537955, B = 885862162, arrivals 87/198. -/
theorem cell8_arrivals :
    iter 87 885862162 = 1 ∧ iter 198 7972759457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885862162 ↔ P 7972759457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 885862162 ≠ iter k 7972759457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3003: u = 675 + 3003*1024 = 3075747, B = 1771630354, arrivals 145/80. -/
theorem cell9_arrivals :
    iter 145 1771630354 = 1 ∧ iter 80 15944673185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1771630354 ↔ P 15944673185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1771630354 ≠ iter k 15944673185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3003: u = 163 + 3003*2048 = 6150307, B = 3542576914, arrivals 127/135. -/
theorem cell10_arrivals :
    iter 127 3542576914 = 1 ∧ iter 135 31883192225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3542576914 ↔ P 31883192225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3542576914 = iter 134 31883192225 := by
  decide +kernel
/-- Cell 11 at j = 3003: u = 1187 + 3003*4096 = 12301475, B = 7085649682, arrivals 147/220. -/
theorem cell11_arrivals :
    iter 147 7085649682 = 1 ∧ iter 220 63770847137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7085649682 ↔ P 63770847137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7085649682 ≠ iter k 63770847137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3003: u = 7331 + 3003*8192 = 24607907, B = 14174154514, arrivals 221/175. -/
theorem cell12_arrivals :
    iter 221 14174154514 = 1 ∧ iter 175 127567390625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14174154514 ↔ P 127567390625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14174154514 = iter 220 127567390625 := by
  decide +kernel
/-- Cell 13 at j = 3003: u = 3235 + 3003*16384 = 49204387, B = 28341726994, arrivals 184/133. -/
theorem cell13_arrivals :
    iter 184 28341726994 = 1 ∧ iter 133 255075542945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28341726994 ↔ P 255075542945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28341726994 ≠ iter k 255075542945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3003: u = 11427 + 3003*32768 = 98413731, B = 56686309138, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 56686309138 = 1 ∧ iter 204 510176782241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56686309138 ↔ P 510176782241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 151676129. -/
theorem cell14_meet : iter 45 56686309138 = iter 45 510176782241 := by
  decide +kernel
/-- Cell 16 at j = 3003: u = 27811 + 3003*131072 = 393637027, B = 226734927634, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 226734927634 = 1 ∧ iter 160 2040614348705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226734927634 ↔ P 2040614348705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 448883462. -/
theorem cell16_meet : iter 28 226734927634 = iter 28 2040614348705 := by
  decide +kernel
/-- Cell 17 at j = 3003: u = 224419 + 3003*262144 = 787442851, B = 453567082258, arrivals 137/221. -/
theorem cell17_arrivals :
    iter 137 453567082258 = 1 ∧ iter 221 4082103740321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453567082258 ↔ P 4082103740321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 453567082258 = iter 220 4082103740321 := by
  decide +kernel
/-- Cell 18 at j = 3003: u = 93347 + 3003*524288 = 1574530211, B = 906929401618, arrivals 162/181. -/
theorem cell18_arrivals :
    iter 162 906929401618 = 1 ∧ iter 181 8162364614561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906929401618 ↔ P 8162364614561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 906929401618 ≠ iter k 8162364614561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3003: u = 409824419 + 3003*452984832 = 1360723274915, B = 783776606351122, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 783776606351122 = 1 ∧ iter 232 7053989457160097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783776606351122 ↔ P 7053989457160097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 144, value 3260. -/
theorem cell28_meet : iter 144 783776606351122 = iter 144 7053989457160097 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3003: [4, 6, 7, 8, 9, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 55362322 ≠ iter k 498260897 ∧
    iter k 221462290 ≠ iter k 1993160609 ∧
    iter k 442830610 ≠ iter k 3985475489 ∧
    iter k 885862162 ≠ iter k 7972759457 ∧
    iter k 1771630354 ≠ iter k 15944673185 ∧
    iter k 7085649682 ≠ iter k 63770847137 ∧
    iter k 28341726994 ≠ iter k 255075542945 ∧
    iter k 906929401618 ≠ iter k 8162364614561 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3003
