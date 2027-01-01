set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3413.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3413, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3413 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3413.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3413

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










/-- Cell 0 at j = 3413: u = 0 + 3413*2 = 6826, B = 3931858, arrivals 114/187. -/
theorem cell0_arrivals :
    iter 114 3931858 = 1 ∧ iter 187 35386721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3931858 ↔ P 35386721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3931858 ≠ iter k 35386721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3413: u = 1 + 3413*4 = 13653, B = 7864210, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7864210 = 1 ∧ iter 161 70777889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7864210 ↔ P 70777889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 29558. -/
theorem cell1_meet : iter 35 7864210 = iter 35 70777889 := by
  decide +kernel
/-- Cell 2 at j = 3413: u = 7 + 3413*8 = 27311, B = 15731218, arrivals 162/162. -/
theorem cell2_arrivals :
    iter 162 15731218 = 1 ∧ iter 162 141580961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15731218 ↔ P 141580961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 1334. -/
theorem cell2_meet : iter 69 15731218 = iter 69 141580961 := by
  decide +kernel
/-- Cell 3 at j = 3413: u = 11 + 3413*16 = 54619, B = 31460626, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 31460626 = 1 ∧ iter 163 283145633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31460626 ↔ P 283145633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 3161. -/
theorem cell3_meet : iter 64 31460626 = iter 64 283145633 := by
  decide +kernel
/-- Cell 4 at j = 3413: u = 19 + 3413*32 = 109235, B = 62919442, arrivals 164/191. -/
theorem cell4_arrivals :
    iter 164 62919442 = 1 ∧ iter 191 566274977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62919442 ↔ P 566274977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62919442 ≠ iter k 566274977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3413: u = 3 + 3413*64 = 218435, B = 125818642, arrivals 119/192. -/
theorem cell5_arrivals :
    iter 119 125818642 = 1 ∧ iter 192 1132367777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125818642 ↔ P 1132367777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125818642 ≠ iter k 1132367777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3413: u = 99 + 3413*128 = 436963, B = 251690770, arrivals 136/166. -/
theorem cell6_arrivals :
    iter 136 251690770 = 1 ∧ iter 166 2265216929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251690770 ↔ P 2265216929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 251690770 = iter 165 2265216929 := by
  decide +kernel
/-- Cell 7 at j = 3413: u = 35 + 3413*256 = 873763, B = 503287570, arrivals 167/121. -/
theorem cell7_arrivals :
    iter 167 503287570 = 1 ∧ iter 121 4529588129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503287570 ↔ P 4529588129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 503287570 = iter 166 4529588129 := by
  decide +kernel
/-- Cell 8 at j = 3413: u = 419 + 3413*512 = 1747875, B = 1006776082, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1006776082 = 1 ∧ iter 138 9060984737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006776082 ↔ P 9060984737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 12770804. -/
theorem cell8_meet : iter 38 1006776082 = iter 38 9060984737 := by
  decide +kernel
/-- Cell 9 at j = 3413: u = 675 + 3413*1024 = 3495587, B = 2013458194, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2013458194 = 1 ∧ iter 169 18121123745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2013458194 ↔ P 18121123745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 42519341. -/
theorem cell9_meet : iter 23 2013458194 = iter 23 18121123745 := by
  decide +kernel
/-- Cell 10 at j = 3413: u = 163 + 3413*2048 = 6989987, B = 4026232594, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 4026232594 = 1 ∧ iter 170 36236093345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4026232594 ↔ P 36236093345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 19152056. -/
theorem cell10_meet : iter 41 4026232594 = iter 41 36236093345 := by
  decide +kernel
/-- Cell 11 at j = 3413: u = 1187 + 3413*4096 = 13980835, B = 8052961042, arrivals 141/236. -/
theorem cell11_arrivals :
    iter 141 8052961042 = 1 ∧ iter 236 72476649377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8052961042 ↔ P 72476649377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8052961042 ≠ iter k 72476649377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3413: u = 7331 + 3413*8192 = 27966627, B = 16108777234, arrivals 153/142. -/
theorem cell12_arrivals :
    iter 153 16108777234 = 1 ∧ iter 142 144978995105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16108777234 ↔ P 144978995105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16108777234 ≠ iter k 144978995105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3413: u = 3235 + 3413*16384 = 55921827, B = 32210972434, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 32210972434 = 1 ∧ iter 200 289898751905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32210972434 ↔ P 289898751905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 15339476. -/
theorem cell13_meet : iter 57 32210972434 = iter 57 289898751905 := by
  decide +kernel
/-- Cell 14 at j = 3413: u = 11427 + 3413*32768 = 111848611, B = 64424800018, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 64424800018 = 1 ∧ iter 201 579823200161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64424800018 ↔ P 579823200161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 136667. -/
theorem cell14_meet : iter 87 64424800018 = iter 87 579823200161 := by
  decide +kernel
/-- Cell 16 at j = 3413: u = 27811 + 3413*131072 = 447376547, B = 257688891154, arrivals 203/184. -/
theorem cell16_arrivals :
    iter 203 257688891154 = 1 ∧ iter 184 2319200020385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257688891154 ↔ P 2319200020385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 257688891154 ≠ iter k 2319200020385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3413: u = 224419 + 3413*262144 = 894921891, B = 515475009298, arrivals 158/223. -/
theorem cell17_arrivals :
    iter 158 515475009298 = 1 ∧ iter 223 4639275083681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515475009298 ↔ P 4639275083681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 515475009298 ≠ iter k 4639275083681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3413: u = 93347 + 3413*524288 = 1789488291, B = 1030745255698, arrivals 205/262. -/
theorem cell18_arrivals :
    iter 205 1030745255698 = 1 ∧ iter 262 9276707301281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030745255698 ↔ P 9276707301281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1030745255698 ≠ iter k 9276707301281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3413: u = 409824419 + 3413*452984832 = 1546447056035, B = 890753504276242, arrivals 229/248. -/
theorem cell28_arrivals :
    iter 229 890753504276242 = 1 ∧ iter 248 8016781538486177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890753504276242 ↔ P 8016781538486177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 890753504276242 ≠ iter k 8016781538486177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3413: [0, 4, 5, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3931858 ≠ iter k 35386721 ∧
    iter k 62919442 ≠ iter k 566274977 ∧
    iter k 125818642 ≠ iter k 1132367777 ∧
    iter k 8052961042 ≠ iter k 72476649377 ∧
    iter k 16108777234 ≠ iter k 144978995105 ∧
    iter k 257688891154 ≠ iter k 2319200020385 ∧
    iter k 515475009298 ≠ iter k 4639275083681 ∧
    iter k 1030745255698 ≠ iter k 9276707301281 ∧
    iter k 890753504276242 ≠ iter k 8016781538486177 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3413
