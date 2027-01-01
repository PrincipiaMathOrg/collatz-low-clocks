set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2436.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2436, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2436 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2436.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2436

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










/-- Cell 0 at j = 2436: u = 0 + 2436*2 = 4872, B = 2806354, arrivals 112/104. -/
theorem cell0_arrivals :
    iter 112 2806354 = 1 ∧ iter 104 25257185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2806354 ↔ P 25257185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2806354 = iter 111 25257185 := by
  decide +kernel
/-- Cell 1 at j = 2436: u = 1 + 2436*4 = 9745, B = 5613202, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 5613202 = 1 ∧ iter 105 50518817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5613202 ↔ P 50518817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 20. -/
theorem cell1_meet : iter 99 5613202 = iter 99 50518817 := by
  decide +kernel
/-- Cell 2 at j = 2436: u = 7 + 2436*8 = 19495, B = 11229202, arrivals 152/152. -/
theorem cell2_arrivals :
    iter 152 11229202 = 1 ∧ iter 152 101062817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11229202 ↔ P 101062817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 135209. -/
theorem cell2_meet : iter 46 11229202 = iter 46 101062817 := by
  decide +kernel
/-- Cell 3 at j = 2436: u = 11 + 2436*16 = 38987, B = 22456594, arrivals 175/142. -/
theorem cell3_arrivals :
    iter 175 22456594 = 1 ∧ iter 142 202109345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22456594 ↔ P 202109345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22456594 ≠ iter k 202109345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2436: u = 19 + 2436*32 = 77971, B = 44911378, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 44911378 = 1 ∧ iter 135 404202401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44911378 ↔ P 404202401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 4801376. -/
theorem cell4_meet : iter 27 44911378 = iter 27 404202401 := by
  decide +kernel
/-- Cell 5 at j = 2436: u = 3 + 2436*64 = 155907, B = 89802514, arrivals 136/266. -/
theorem cell5_arrivals :
    iter 136 89802514 = 1 ∧ iter 266 808222625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89802514 ↔ P 808222625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 265, value 2. -/
theorem cell5_meet : iter 265 89802514 = iter 265 808222625 := by
  decide +kernel
/-- Cell 6 at j = 2436: u = 99 + 2436*128 = 311907, B = 179658514, arrivals 137/164. -/
theorem cell6_arrivals :
    iter 137 179658514 = 1 ∧ iter 164 1616926625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179658514 ↔ P 1616926625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 179658514 ≠ iter k 1616926625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2436: u = 35 + 2436*256 = 623651, B = 359223058, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 359223058 = 1 ∧ iter 184 3233007521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359223058 ↔ P 3233007521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35962868. -/
theorem cell7_meet : iter 16 359223058 = iter 16 3233007521 := by
  decide +kernel
/-- Cell 8 at j = 2436: u = 419 + 2436*512 = 1247651, B = 718647058, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 718647058 = 1 ∧ iter 96 6467823521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718647058 ↔ P 6467823521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 180272. -/
theorem cell8_meet : iter 50 718647058 = iter 50 6467823521 := by
  decide +kernel
/-- Cell 9 at j = 2436: u = 675 + 2436*1024 = 2495139, B = 1437200146, arrivals 140/170. -/
theorem cell9_arrivals :
    iter 140 1437200146 = 1 ∧ iter 170 12934801313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1437200146 ↔ P 12934801313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1437200146 = iter 169 12934801313 := by
  decide +kernel
/-- Cell 10 at j = 2436: u = 163 + 2436*2048 = 4989091, B = 2873716498, arrivals 76/168. -/
theorem cell10_arrivals :
    iter 76 2873716498 = 1 ∧ iter 168 25863448481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2873716498 ↔ P 25863448481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2873716498 = iter 167 25863448481 := by
  decide +kernel
/-- Cell 11 at j = 2436: u = 1187 + 2436*4096 = 9979043, B = 5747928850, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 5747928850 = 1 ∧ iter 115 51731359649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5747928850 ↔ P 51731359649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 307248896. -/
theorem cell11_meet : iter 28 5747928850 = iter 28 51731359649 := by
  decide +kernel
/-- Cell 12 at j = 2436: u = 7331 + 2436*8192 = 19963043, B = 11498712850, arrivals 162/273. -/
theorem cell12_arrivals :
    iter 162 11498712850 = 1 ∧ iter 273 103488415649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11498712850 ↔ P 103488415649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11498712850 ≠ iter k 103488415649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2436: u = 3235 + 2436*16384 = 39914659, B = 22990843666, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 22990843666 = 1 ∧ iter 136 206917592993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22990843666 ↔ P 206917592993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 518462849. -/
theorem cell13_meet : iter 34 22990843666 = iter 34 206917592993 := by
  decide +kernel
/-- Cell 14 at j = 2436: u = 11427 + 2436*32768 = 79834275, B = 45984542482, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 45984542482 = 1 ∧ iter 134 413860882337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45984542482 ↔ P 413860882337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 437480192. -/
theorem cell14_meet : iter 40 45984542482 = iter 40 413860882337 := by
  decide +kernel
/-- Cell 16 at j = 2436: u = 27811 + 2436*131072 = 319319203, B = 183927861010, arrivals 220/204. -/
theorem cell16_arrivals :
    iter 220 183927861010 = 1 ∧ iter 204 1655350749089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183927861010 ↔ P 1655350749089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 183927861010 = iter 219 1655350749089 := by
  decide +kernel
/-- Cell 17 at j = 2436: u = 224419 + 2436*262144 = 638807203, B = 367952949010, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 367952949010 = 1 ∧ iter 140 3311576541089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367952949010 ↔ P 3311576541089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 36464276. -/
theorem cell17_meet : iter 45 367952949010 = iter 45 3311576541089 := by
  decide +kernel
/-- Cell 18 at j = 2436: u = 93347 + 2436*524288 = 1277258915, B = 735701135122, arrivals 206/195. -/
theorem cell18_arrivals :
    iter 206 735701135122 = 1 ∧ iter 195 6621310216097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735701135122 ↔ P 6621310216097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 735701135122 ≠ iter k 6621310216097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2436: u = 409824419 + 2436*452984832 = 1103880875171, B = 635835384098578, arrivals 284/284. -/
theorem cell28_arrivals :
    iter 284 635835384098578 = 1 ∧ iter 284 5722518456887201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635835384098578 ↔ P 5722518456887201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 45470810234. -/
theorem cell28_meet : iter 74 635835384098578 = iter 74 5722518456887201 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2436: [3, 6, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22456594 ≠ iter k 202109345 ∧
    iter k 179658514 ≠ iter k 1616926625 ∧
    iter k 11498712850 ≠ iter k 103488415649 ∧
    iter k 735701135122 ≠ iter k 6621310216097 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2436
