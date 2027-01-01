set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3437.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3437, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3437 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3437.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3437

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










/-- Cell 0 at j = 3437: u = 0 + 3437*2 = 6874, B = 3959506, arrivals 84/130. -/
theorem cell0_arrivals :
    iter 84 3959506 = 1 ∧ iter 130 35635553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3959506 ↔ P 35635553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 3959506 = iter 129 35635553 := by
  decide +kernel
/-- Cell 1 at j = 3437: u = 1 + 3437*4 = 13749, B = 7919506, arrivals 123/188. -/
theorem cell1_arrivals :
    iter 123 7919506 = 1 ∧ iter 188 71275553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7919506 ↔ P 71275553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7919506 ≠ iter k 71275553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3437: u = 7 + 3437*8 = 27503, B = 15841810, arrivals 67/132. -/
theorem cell2_arrivals :
    iter 67 15841810 = 1 ∧ iter 132 142576289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15841810 ↔ P 142576289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15841810 ≠ iter k 142576289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3437: u = 11 + 3437*16 = 55003, B = 31681810, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 31681810 = 1 ∧ iter 87 285136289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31681810 ↔ P 285136289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 4516040. -/
theorem cell3_meet : iter 25 31681810 = iter 25 285136289 := by
  decide +kernel
/-- Cell 4 at j = 3437: u = 19 + 3437*32 = 110003, B = 63361810, arrivals 145/134. -/
theorem cell4_arrivals :
    iter 145 63361810 = 1 ∧ iter 134 570256289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63361810 ↔ P 570256289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63361810 ≠ iter k 570256289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3437: u = 3 + 3437*64 = 219971, B = 126703378, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 126703378 = 1 ∧ iter 119 1140330401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126703378 ↔ P 1140330401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 12204776. -/
theorem cell5_meet : iter 43 126703378 = iter 43 1140330401 := by
  decide +kernel
/-- Cell 6 at j = 3437: u = 99 + 3437*128 = 440035, B = 253460242, arrivals 90/212. -/
theorem cell6_arrivals :
    iter 90 253460242 = 1 ∧ iter 212 2281142177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253460242 ↔ P 2281142177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 253460242 = iter 211 2281142177 := by
  decide +kernel
/-- Cell 7 at j = 3437: u = 35 + 3437*256 = 879907, B = 506826514, arrivals 194/91. -/
theorem cell7_arrivals :
    iter 194 506826514 = 1 ∧ iter 91 4561438625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506826514 ↔ P 4561438625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 506826514 ≠ iter k 4561438625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3437: u = 419 + 3437*512 = 1760163, B = 1013853970, arrivals 214/195. -/
theorem cell8_arrivals :
    iter 214 1013853970 = 1 ∧ iter 195 9124685729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013853970 ↔ P 9124685729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1013853970 ≠ iter k 9124685729 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3437: u = 675 + 3437*1024 = 3520163, B = 2027613970, arrivals 120/188. -/
theorem cell9_arrivals :
    iter 120 2027613970 = 1 ∧ iter 188 18248525729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2027613970 ↔ P 18248525729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 2027613970 = iter 187 18248525729 := by
  decide +kernel
/-- Cell 10 at j = 3437: u = 163 + 3437*2048 = 7039139, B = 4054544146, arrivals 140/192. -/
theorem cell10_arrivals :
    iter 140 4054544146 = 1 ∧ iter 192 36490897313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4054544146 ↔ P 36490897313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 4054544146 = iter 191 36490897313 := by
  decide +kernel
/-- Cell 11 at j = 3437: u = 1187 + 3437*4096 = 14079139, B = 8109584146, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8109584146 = 1 ∧ iter 141 72986257313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8109584146 ↔ P 72986257313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 692. -/
theorem cell11_meet : iter 117 8109584146 = iter 117 72986257313 := by
  decide +kernel
/-- Cell 12 at j = 3437: u = 7331 + 3437*8192 = 28163235, B = 16222023442, arrivals 161/142. -/
theorem cell12_arrivals :
    iter 161 16222023442 = 1 ∧ iter 142 145998210977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16222023442 ↔ P 145998210977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16222023442 ≠ iter k 145998210977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3437: u = 3235 + 3437*16384 = 56315043, B = 32437464850, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 32437464850 = 1 ∧ iter 135 291937183649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32437464850 ↔ P 291937183649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 93, value 9677. -/
theorem cell13_meet : iter 93 32437464850 = iter 93 291937183649 := by
  decide +kernel
/-- Cell 14 at j = 3437: u = 11427 + 3437*32768 = 112635043, B = 64877784850, arrivals 144/285. -/
theorem cell14_arrivals :
    iter 144 64877784850 = 1 ∧ iter 285 583900063649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64877784850 ↔ P 583900063649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64877784850 ≠ iter k 583900063649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3437: u = 27811 + 3437*131072 = 450522275, B = 259500830482, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 259500830482 = 1 ∧ iter 146 2335507474337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259500830482 ↔ P 2335507474337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 692. -/
theorem cell16_meet : iter 122 259500830482 = iter 122 2335507474337 := by
  decide +kernel
/-- Cell 17 at j = 3437: u = 224419 + 3437*262144 = 901213347, B = 519098887954, arrivals 166/196. -/
theorem cell17_arrivals :
    iter 166 519098887954 = 1 ∧ iter 196 4671889991585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519098887954 ↔ P 4671889991585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 519098887954 = iter 195 4671889991585 := by
  decide +kernel
/-- Cell 18 at j = 3437: u = 93347 + 3437*524288 = 1802071203, B = 1037993013010, arrivals 148/308. -/
theorem cell18_arrivals :
    iter 148 1037993013010 = 1 ∧ iter 308 9341937117089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037993013010 ↔ P 9341937117089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 307, value 2. -/
theorem cell18_meet : iter 307 1037993013010 = iter 307 9341937117089 := by
  decide +kernel
/-- Cell 28 at j = 3437: u = 409824419 + 3437*452984832 = 1557318692003, B = 897015566593810, arrivals 294/202. -/
theorem cell28_arrivals :
    iter 294 897015566593810 = 1 ∧ iter 202 8073140099344289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897015566593810 ↔ P 8073140099344289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 897015566593810 = iter 293 8073140099344289 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3437: [1, 2, 4, 7, 8, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7919506 ≠ iter k 71275553 ∧
    iter k 15841810 ≠ iter k 142576289 ∧
    iter k 63361810 ≠ iter k 570256289 ∧
    iter k 506826514 ≠ iter k 4561438625 ∧
    iter k 1013853970 ≠ iter k 9124685729 ∧
    iter k 16222023442 ≠ iter k 145998210977 ∧
    iter k 64877784850 ≠ iter k 583900063649 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3437
