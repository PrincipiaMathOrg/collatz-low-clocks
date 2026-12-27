set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2954.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2954, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2954 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2954.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2954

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










/-- Cell 0 at j = 2954: u = 0 + 2954*2 = 5908, B = 3403090, arrivals 117/125. -/
theorem cell0_arrivals :
    iter 117 3403090 = 1 ∧ iter 125 30627809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3403090 ↔ P 30627809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3403090 = iter 124 30627809 := by
  decide +kernel
/-- Cell 1 at j = 2954: u = 1 + 2954*4 = 11817, B = 6806674, arrivals 145/164. -/
theorem cell1_arrivals :
    iter 145 6806674 = 1 ∧ iter 164 61260065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6806674 ↔ P 61260065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6806674 ≠ iter k 61260065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2954: u = 7 + 2954*8 = 23639, B = 13616146, arrivals 62/119. -/
theorem cell2_arrivals :
    iter 62 13616146 = 1 ∧ iter 119 122545313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13616146 ↔ P 122545313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13616146 ≠ iter k 122545313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2954: u = 11 + 2954*16 = 47275, B = 27230482, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27230482 = 1 ∧ iter 109 245074337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27230482 ↔ P 245074337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 1228142. -/
theorem cell3_meet : iter 33 27230482 = iter 33 245074337 := by
  decide +kernel
/-- Cell 4 at j = 2954: u = 19 + 2954*32 = 94547, B = 54459154, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 54459154 = 1 ∧ iter 110 490132385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54459154 ↔ P 490132385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 5546. -/
theorem cell4_meet : iter 83 54459154 = iter 83 490132385 := by
  decide +kernel
/-- Cell 5 at j = 2954: u = 3 + 2954*64 = 189059, B = 108898066, arrivals 122/130. -/
theorem cell5_arrivals :
    iter 122 108898066 = 1 ∧ iter 130 980082593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108898066 ↔ P 980082593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 108898066 = iter 129 980082593 := by
  decide +kernel
/-- Cell 6 at j = 2954: u = 99 + 2954*128 = 378211, B = 217849618, arrivals 150/229. -/
theorem cell6_arrivals :
    iter 150 217849618 = 1 ∧ iter 229 1960646561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217849618 ↔ P 1960646561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 217849618 ≠ iter k 1960646561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2954: u = 35 + 2954*256 = 756259, B = 435605266, arrivals 151/208. -/
theorem cell7_arrivals :
    iter 151 435605266 = 1 ∧ iter 208 3920447393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435605266 ↔ P 3920447393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 435605266 ≠ iter k 3920447393 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2954: u = 419 + 2954*512 = 1512867, B = 871411474, arrivals 163/152. -/
theorem cell8_arrivals :
    iter 163 871411474 = 1 ∧ iter 152 7842703265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871411474 ↔ P 7842703265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 871411474 ≠ iter k 7842703265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2954: u = 675 + 2954*1024 = 3025571, B = 1742728978, arrivals 237/172. -/
theorem cell9_arrivals :
    iter 237 1742728978 = 1 ∧ iter 172 15684560801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1742728978 ↔ P 15684560801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1742728978 ≠ iter k 15684560801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2954: u = 163 + 2954*2048 = 6049955, B = 3484774162, arrivals 233/135. -/
theorem cell10_arrivals :
    iter 233 3484774162 = 1 ∧ iter 135 31362967457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3484774162 ↔ P 31362967457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 232, value 2. -/
theorem cell10_meet : iter 232 3484774162 = iter 232 31362967457 := by
  decide +kernel
/-- Cell 11 at j = 2954: u = 1187 + 2954*4096 = 12100771, B = 6970044178, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6970044178 = 1 ∧ iter 174 62730397601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6970044178 ↔ P 62730397601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 20. -/
theorem cell11_meet : iter 168 6970044178 = iter 168 62730397601 := by
  decide +kernel
/-- Cell 12 at j = 2954: u = 7331 + 2954*8192 = 24206499, B = 13942943506, arrivals 99/175. -/
theorem cell12_arrivals :
    iter 99 13942943506 = 1 ∧ iter 175 125486491553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13942943506 ↔ P 125486491553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13942943506 = iter 174 125486491553 := by
  decide +kernel
/-- Cell 13 at j = 2954: u = 3235 + 2954*16384 = 48401571, B = 27879304978, arrivals 92/222. -/
theorem cell13_arrivals :
    iter 92 27879304978 = 1 ∧ iter 222 250913744801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27879304978 ↔ P 250913744801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 27879304978 = iter 221 250913744801 := by
  decide +kernel
/-- Cell 14 at j = 2954: u = 11427 + 2954*32768 = 96808099, B = 55761465106, arrivals 120/158. -/
theorem cell14_arrivals :
    iter 120 55761465106 = 1 ∧ iter 158 501853185953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55761465106 ↔ P 501853185953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 55761465106 = iter 157 501853185953 := by
  decide +kernel
/-- Cell 16 at j = 2954: u = 27811 + 2954*131072 = 387214499, B = 223035551506, arrivals 225/179. -/
theorem cell16_arrivals :
    iter 225 223035551506 = 1 ∧ iter 179 2007319963553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223035551506 ↔ P 2007319963553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 224, value 2. -/
theorem cell16_meet : iter 224 223035551506 = iter 224 2007319963553 := by
  decide +kernel
/-- Cell 17 at j = 2954: u = 224419 + 2954*262144 = 774597795, B = 446168330002, arrivals 156/245. -/
theorem cell17_arrivals :
    iter 156 446168330002 = 1 ∧ iter 245 4015514970017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446168330002 ↔ P 4015514970017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 446168330002 ≠ iter k 4015514970017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2954: u = 93347 + 2954*524288 = 1548840099, B = 892131897106, arrivals 181/192. -/
theorem cell18_arrivals :
    iter 181 892131897106 = 1 ∧ iter 192 8029187073953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892131897106 ↔ P 8029187073953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 892131897106 ≠ iter k 8029187073953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2954: u = 409824419 + 2954*452984832 = 1338527018147, B = 770991562452754, arrivals 232/262. -/
theorem cell28_arrivals :
    iter 232 770991562452754 = 1 ∧ iter 262 6938924062074785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770991562452754 ↔ P 6938924062074785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 261, value 2. -/
theorem cell28_meet : iter 261 770991562452754 = iter 261 6938924062074785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2954: [1, 2, 6, 7, 8, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6806674 ≠ iter k 61260065 ∧
    iter k 13616146 ≠ iter k 122545313 ∧
    iter k 217849618 ≠ iter k 1960646561 ∧
    iter k 435605266 ≠ iter k 3920447393 ∧
    iter k 871411474 ≠ iter k 7842703265 ∧
    iter k 1742728978 ≠ iter k 15684560801 ∧
    iter k 446168330002 ≠ iter k 4015514970017 ∧
    iter k 892131897106 ≠ iter k 8029187073953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2954
