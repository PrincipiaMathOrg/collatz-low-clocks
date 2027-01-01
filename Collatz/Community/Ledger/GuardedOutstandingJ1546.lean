set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1546.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1546, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1546 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1546.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1546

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










/-- Cell 0 at j = 1546: u = 0 + 1546*2 = 3092, B = 1781074, arrivals 81/97. -/
theorem cell0_arrivals :
    iter 81 1781074 = 1 ∧ iter 97 16029665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1781074 ↔ P 16029665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1781074 = iter 96 16029665 := by
  decide +kernel
/-- Cell 1 at j = 1546: u = 1 + 1546*4 = 6185, B = 3562642, arrivals 106/87. -/
theorem cell1_arrivals :
    iter 106 3562642 = 1 ∧ iter 87 32063777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3562642 ↔ P 32063777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3562642 ≠ iter k 32063777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1546: u = 7 + 1546*8 = 12375, B = 7128082, arrivals 69/180. -/
theorem cell2_arrivals :
    iter 69 7128082 = 1 ∧ iter 180 64152737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7128082 ↔ P 64152737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7128082 ≠ iter k 64152737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1546: u = 11 + 1546*16 = 24747, B = 14254354, arrivals 70/154. -/
theorem cell3_arrivals :
    iter 70 14254354 = 1 ∧ iter 154 128289185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14254354 ↔ P 128289185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 14254354 = iter 153 128289185 := by
  decide +kernel
/-- Cell 4 at j = 1546: u = 19 + 1546*32 = 49491, B = 28506898, arrivals 101/117. -/
theorem cell4_arrivals :
    iter 101 28506898 = 1 ∧ iter 117 256562081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28506898 ↔ P 256562081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 28506898 = iter 116 256562081 := by
  decide +kernel
/-- Cell 5 at j = 1546: u = 3 + 1546*64 = 98947, B = 56993554, arrivals 102/86. -/
theorem cell5_arrivals :
    iter 102 56993554 = 1 ∧ iter 86 512941985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56993554 ↔ P 512941985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 56993554 = iter 101 512941985 := by
  decide +kernel
/-- Cell 6 at j = 1546: u = 99 + 1546*128 = 197987, B = 114040594, arrivals 73/176. -/
theorem cell6_arrivals :
    iter 73 114040594 = 1 ∧ iter 176 1026365345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114040594 ↔ P 1026365345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 114040594 ≠ iter k 1026365345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1546: u = 35 + 1546*256 = 395811, B = 227987218, arrivals 74/150. -/
theorem cell7_arrivals :
    iter 74 227987218 = 1 ∧ iter 150 2051884961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227987218 ↔ P 2051884961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 227987218 = iter 149 2051884961 := by
  decide +kernel
/-- Cell 8 at j = 1546: u = 419 + 1546*512 = 791971, B = 456175378, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 456175378 = 1 ∧ iter 178 4105578401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456175378 ↔ P 4105578401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 5786516. -/
theorem cell8_meet : iter 38 456175378 = iter 38 4105578401 := by
  decide +kernel
/-- Cell 9 at j = 1546: u = 675 + 1546*1024 = 1583779, B = 912256786, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 912256786 = 1 ∧ iter 106 8210311073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912256786 ↔ P 8210311073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 73145450. -/
theorem cell9_meet : iter 29 912256786 = iter 29 8210311073 := by
  decide +kernel
/-- Cell 10 at j = 1546: u = 163 + 1546*2048 = 3166371, B = 1823829778, arrivals 180/161. -/
theorem cell10_arrivals :
    iter 180 1823829778 = 1 ∧ iter 161 16414468001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1823829778 ↔ P 16414468001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1823829778 ≠ iter k 16414468001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1546: u = 1187 + 1546*4096 = 6333603, B = 3648155410, arrivals 219/219. -/
theorem cell11_arrivals :
    iter 219 3648155410 = 1 ∧ iter 219 32833398689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3648155410 ↔ P 32833398689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 29284220. -/
theorem cell11_meet : iter 45 3648155410 = iter 45 32833398689 := by
  decide +kernel
/-- Cell 12 at j = 1546: u = 7331 + 1546*8192 = 12672163, B = 7299165970, arrivals 190/201. -/
theorem cell12_arrivals :
    iter 190 7299165970 = 1 ∧ iter 201 65692493729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7299165970 ↔ P 65692493729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7299165970 ≠ iter k 65692493729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1546: u = 3235 + 1546*16384 = 25332899, B = 14591749906, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 14591749906 = 1 ∧ iter 156 131325749153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14591749906 ↔ P 131325749153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 9173. -/
theorem cell13_meet : iter 84 14591749906 = iter 84 131325749153 := by
  decide +kernel
/-- Cell 14 at j = 1546: u = 11427 + 1546*32768 = 50670755, B = 29186354962, arrivals 81/222. -/
theorem cell14_arrivals :
    iter 81 29186354962 = 1 ∧ iter 222 262677194657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29186354962 ↔ P 262677194657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29186354962 ≠ iter k 262677194657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1546: u = 27811 + 1546*131072 = 202665123, B = 116735110930, arrivals 186/251. -/
theorem cell16_arrivals :
    iter 186 116735110930 = 1 ∧ iter 251 1050615998369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116735110930 ↔ P 1050615998369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116735110930 ≠ iter k 1050615998369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1546: u = 224419 + 1546*262144 = 405499043, B = 233567448850, arrivals 98/214. -/
theorem cell17_arrivals :
    iter 98 233567448850 = 1 ∧ iter 214 2102107039649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233567448850 ↔ P 2102107039649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 233567448850 = iter 213 2102107039649 := by
  decide +kernel
/-- Cell 18 at j = 1546: u = 93347 + 1546*524288 = 810642595, B = 466930134802, arrivals 207/215. -/
theorem cell18_arrivals :
    iter 207 466930134802 = 1 ∧ iter 215 4202371213217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466930134802 ↔ P 4202371213217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 466930134802 = iter 214 4202371213217 := by
  decide +kernel
/-- Cell 28 at j = 1546: u = 409824419 + 1546*452984832 = 700724374691, B = 403617239822098, arrivals 193/277. -/
theorem cell28_arrivals :
    iter 193 403617239822098 = 1 ∧ iter 277 3632555158398881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403617239822098 ↔ P 3632555158398881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 403617239822098 = iter 276 3632555158398881 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1546: [1, 2, 6, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3562642 ≠ iter k 32063777 ∧
    iter k 7128082 ≠ iter k 64152737 ∧
    iter k 114040594 ≠ iter k 1026365345 ∧
    iter k 1823829778 ≠ iter k 16414468001 ∧
    iter k 7299165970 ≠ iter k 65692493729 ∧
    iter k 29186354962 ≠ iter k 262677194657 ∧
    iter k 116735110930 ≠ iter k 1050615998369 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1546
