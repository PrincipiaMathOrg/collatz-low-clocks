set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 658.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 658, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 658 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 658.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ658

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










/-- Cell 0 at j = 658: u = 0 + 658*2 = 1316, B = 758098, arrivals 118/80. -/
theorem cell0_arrivals :
    iter 118 758098 = 1 ∧ iter 80 6822881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758098 ↔ P 6822881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 758098 = iter 117 6822881 := by
  decide +kernel
/-- Cell 1 at j = 658: u = 1 + 658*4 = 2633, B = 1516690, arrivals 57/146. -/
theorem cell1_arrivals :
    iter 57 1516690 = 1 ∧ iter 146 13650209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1516690 ↔ P 13650209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1516690 ≠ iter k 13650209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 658: u = 7 + 658*8 = 5271, B = 3036178, arrivals 63/90. -/
theorem cell2_arrivals :
    iter 63 3036178 = 1 ∧ iter 90 27325601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3036178 ↔ P 27325601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3036178 ≠ iter k 27325601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 658: u = 11 + 658*16 = 10539, B = 6070546, arrivals 140/75. -/
theorem cell3_arrivals :
    iter 140 6070546 = 1 ∧ iter 75 54634913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6070546 ↔ P 54634913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6070546 ≠ iter k 54634913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 658: u = 19 + 658*32 = 21075, B = 12139282, arrivals 76/160. -/
theorem cell4_arrivals :
    iter 76 12139282 = 1 ∧ iter 160 109253537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12139282 ↔ P 109253537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 12139282 = iter 159 109253537 := by
  decide +kernel
/-- Cell 5 at j = 658: u = 3 + 658*64 = 42115, B = 24258322, arrivals 188/142. -/
theorem cell5_arrivals :
    iter 188 24258322 = 1 ∧ iter 142 218324897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24258322 ↔ P 218324897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 187, value 2. -/
theorem cell5_meet : iter 187 24258322 = iter 187 218324897 := by
  decide +kernel
/-- Cell 6 at j = 658: u = 99 + 658*128 = 84323, B = 48570130, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 48570130 = 1 ∧ iter 86 437131169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48570130 ↔ P 437131169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 3461681. -/
theorem cell6_meet : iter 26 48570130 = iter 26 437131169 := by
  decide +kernel
/-- Cell 7 at j = 658: u = 35 + 658*256 = 168483, B = 97046290, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 97046290 = 1 ∧ iter 171 873416609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97046290 ↔ P 873416609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 2077346. -/
theorem cell7_meet : iter 42 97046290 = iter 42 873416609 := by
  decide +kernel
/-- Cell 8 at j = 658: u = 419 + 658*512 = 337315, B = 194293522, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 194293522 = 1 ∧ iter 96 1748641697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194293522 ↔ P 1748641697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 32824055. -/
theorem cell8_meet : iter 20 194293522 = iter 20 1748641697 := by
  decide +kernel
/-- Cell 9 at j = 658: u = 675 + 658*1024 = 674467, B = 388493074, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 388493074 = 1 ∧ iter 135 3496437665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388493074 ↔ P 3496437665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 12306044. -/
theorem cell9_meet : iter 24 388493074 = iter 24 3496437665 := by
  decide +kernel
/-- Cell 10 at j = 658: u = 163 + 658*2048 = 1347747, B = 776302354, arrivals 128/155. -/
theorem cell10_arrivals :
    iter 128 776302354 = 1 ∧ iter 155 6986721185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776302354 ↔ P 6986721185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 776302354 ≠ iter k 6986721185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 658: u = 1187 + 658*4096 = 2696355, B = 1553100562, arrivals 156/151. -/
theorem cell11_arrivals :
    iter 156 1553100562 = 1 ∧ iter 151 13977905057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1553100562 ↔ P 13977905057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1553100562 ≠ iter k 13977905057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 658: u = 7331 + 658*8192 = 5397667, B = 3109056274, arrivals 111/168. -/
theorem cell12_arrivals :
    iter 111 3109056274 = 1 ∧ iter 168 27981506465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3109056274 ↔ P 27981506465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3109056274 ≠ iter k 27981506465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 658: u = 3235 + 658*16384 = 10783907, B = 6211530514, arrivals 150/150. -/
theorem cell13_arrivals :
    iter 150 6211530514 = 1 ∧ iter 150 55903774625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6211530514 ↔ P 55903774625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 20751887. -/
theorem cell13_meet : iter 32 6211530514 = iter 32 55903774625 := by
  decide +kernel
/-- Cell 14 at j = 658: u = 11427 + 658*32768 = 21572771, B = 12425916178, arrivals 159/170. -/
theorem cell14_arrivals :
    iter 159 12425916178 = 1 ∧ iter 170 111833245601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12425916178 ↔ P 111833245601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12425916178 ≠ iter k 111833245601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 658: u = 27811 + 658*131072 = 86273187, B = 49693355794, arrivals 134/153. -/
theorem cell16_arrivals :
    iter 134 49693355794 = 1 ∧ iter 153 447240202145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49693355794 ↔ P 447240202145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49693355794 ≠ iter k 447240202145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 658: u = 224419 + 658*262144 = 172715171, B = 99483938578, arrivals 154/154. -/
theorem cell17_arrivals :
    iter 154 99483938578 = 1 ∧ iter 154 895355447201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99483938578 ↔ P 895355447201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 146225. -/
theorem cell17_meet : iter 59 99483938578 = iter 59 895355447201 := by
  decide +kernel
/-- Cell 18 at j = 658: u = 93347 + 658*524288 = 345074851, B = 198763114258, arrivals 182/274. -/
theorem cell18_arrivals :
    iter 182 198763114258 = 1 ∧ iter 274 1788868028321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198763114258 ↔ P 1788868028321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 273, value 2. -/
theorem cell18_meet : iter 273 198763114258 = iter 273 1788868028321 := by
  decide +kernel
/-- Cell 28 at j = 658: u = 409824419 + 658*452984832 = 298473843875, B = 171920934072082, arrivals 317/217. -/
theorem cell28_arrivals :
    iter 317 171920934072082 = 1 ∧ iter 217 1547288406648737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171920934072082 ↔ P 1547288406648737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 316, value 2. -/
theorem cell28_meet : iter 316 171920934072082 = iter 316 1547288406648737 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 658: [1, 2, 3, 10, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1516690 ≠ iter k 13650209 ∧
    iter k 3036178 ≠ iter k 27325601 ∧
    iter k 6070546 ≠ iter k 54634913 ∧
    iter k 776302354 ≠ iter k 6986721185 ∧
    iter k 1553100562 ≠ iter k 13977905057 ∧
    iter k 3109056274 ≠ iter k 27981506465 ∧
    iter k 12425916178 ≠ iter k 111833245601 ∧
    iter k 49693355794 ≠ iter k 447240202145 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ658
