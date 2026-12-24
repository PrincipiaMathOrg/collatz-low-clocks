set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1543.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1543, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1543 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1543.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1543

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










/-- Cell 0 at j = 1543: u = 0 + 1543*2 = 3086, B = 1777618, arrivals 170/151. -/
theorem cell0_arrivals :
    iter 170 1777618 = 1 ∧ iter 151 15998561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1777618 ↔ P 15998561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1777618 ≠ iter k 15998561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1543: u = 1 + 1543*4 = 6173, B = 3555730, arrivals 106/182. -/
theorem cell1_arrivals :
    iter 106 3555730 = 1 ∧ iter 182 32001569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3555730 ↔ P 32001569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 3555730 = iter 181 32001569 := by
  decide +kernel
/-- Cell 2 at j = 1543: u = 7 + 1543*8 = 12351, B = 7114258, arrivals 137/137. -/
theorem cell2_arrivals :
    iter 137 7114258 = 1 ∧ iter 137 64028321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7114258 ↔ P 64028321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 463097. -/
theorem cell2_meet : iter 61 7114258 = iter 61 64028321 := by
  decide +kernel
/-- Cell 3 at j = 1543: u = 11 + 1543*16 = 24699, B = 14226706, arrivals 70/146. -/
theorem cell3_arrivals :
    iter 70 14226706 = 1 ∧ iter 146 128040353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14226706 ↔ P 128040353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 14226706 = iter 145 128040353 := by
  decide +kernel
/-- Cell 4 at j = 1543: u = 19 + 1543*32 = 49395, B = 28451602, arrivals 85/174. -/
theorem cell4_arrivals :
    iter 85 28451602 = 1 ∧ iter 174 256064417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28451602 ↔ P 256064417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28451602 ≠ iter k 256064417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1543: u = 3 + 1543*64 = 98755, B = 56882962, arrivals 86/175. -/
theorem cell5_arrivals :
    iter 86 56882962 = 1 ∧ iter 175 511946657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56882962 ↔ P 511946657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56882962 ≠ iter k 511946657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1543: u = 99 + 1543*128 = 197603, B = 113819410, arrivals 73/122. -/
theorem cell6_arrivals :
    iter 73 113819410 = 1 ∧ iter 122 1024374689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113819410 ↔ P 1024374689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113819410 ≠ iter k 1024374689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1543: u = 35 + 1543*256 = 395043, B = 227544850, arrivals 104/177. -/
theorem cell7_arrivals :
    iter 104 227544850 = 1 ∧ iter 177 2047903649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227544850 ↔ P 2047903649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 227544850 ≠ iter k 2047903649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1543: u = 419 + 1543*512 = 790435, B = 455290642, arrivals 216/216. -/
theorem cell8_arrivals :
    iter 216 455290642 = 1 ∧ iter 216 4097615777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455290642 ↔ P 4097615777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 398. -/
theorem cell8_meet : iter 139 455290642 = iter 139 4097615777 := by
  decide +kernel
/-- Cell 9 at j = 1543: u = 675 + 1543*1024 = 1580707, B = 910487314, arrivals 95/125. -/
theorem cell9_arrivals :
    iter 95 910487314 = 1 ∧ iter 125 8194385825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910487314 ↔ P 8194385825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 910487314 = iter 124 8194385825 := by
  decide +kernel
/-- Cell 10 at j = 1543: u = 163 + 1543*2048 = 3160227, B = 1820290834, arrivals 91/142. -/
theorem cell10_arrivals :
    iter 91 1820290834 = 1 ∧ iter 142 16382617505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1820290834 ↔ P 16382617505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1820290834 ≠ iter k 16382617505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1543: u = 1187 + 1543*4096 = 6321315, B = 3641077522, arrivals 92/181. -/
theorem cell11_arrivals :
    iter 92 3641077522 = 1 ∧ iter 181 32769697697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3641077522 ↔ P 32769697697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3641077522 ≠ iter k 32769697697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1543: u = 7331 + 1543*8192 = 12647587, B = 7285010194, arrivals 220/220. -/
theorem cell12_arrivals :
    iter 220 7285010194 = 1 ∧ iter 220 65565091745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7285010194 ↔ P 65565091745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 81, value 329690. -/
theorem cell12_meet : iter 81 7285010194 = iter 81 65565091745 := by
  decide +kernel
/-- Cell 13 at j = 1543: u = 3235 + 1543*16384 = 25283747, B = 14563438354, arrivals 210/210. -/
theorem cell13_arrivals :
    iter 210 14563438354 = 1 ∧ iter 210 131070945185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14563438354 ↔ P 131070945185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 4165931. -/
theorem cell13_meet : iter 72 14563438354 = iter 72 131070945185 := by
  decide +kernel
/-- Cell 14 at j = 1543: u = 11427 + 1543*32768 = 50572451, B = 29129731858, arrivals 127/263. -/
theorem cell14_arrivals :
    iter 127 29129731858 = 1 ∧ iter 263 262167586721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29129731858 ↔ P 262167586721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 262, value 2. -/
theorem cell14_meet : iter 262 29129731858 = iter 262 262167586721 := by
  decide +kernel
/-- Cell 16 at j = 1543: u = 27811 + 1543*131072 = 202271907, B = 116508618514, arrivals 129/186. -/
theorem cell16_arrivals :
    iter 129 116508618514 = 1 ∧ iter 186 1048577566625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116508618514 ↔ P 1048577566625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116508618514 ≠ iter k 1048577566625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1543: u = 224419 + 1543*262144 = 404712611, B = 233114464018, arrivals 225/152. -/
theorem cell17_arrivals :
    iter 225 233114464018 = 1 ∧ iter 152 2098030176161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233114464018 ↔ P 2098030176161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 233114464018 ≠ iter k 2098030176161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1543: u = 93347 + 1543*524288 = 809069731, B = 466024165138, arrivals 115/215. -/
theorem cell18_arrivals :
    iter 115 466024165138 = 1 ∧ iter 215 4194217486241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466024165138 ↔ P 4194217486241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 466024165138 = iter 214 4194217486241 := by
  decide +kernel
/-- Cell 28 at j = 1543: u = 409824419 + 1543*452984832 = 699365420195, B = 402834482032402, arrivals 361/174. -/
theorem cell28_arrivals :
    iter 361 402834482032402 = 1 ∧ iter 174 3625510338291617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402834482032402 ↔ P 3625510338291617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 402834482032402 ≠ iter k 3625510338291617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1543: [0, 4, 5, 6, 7, 10, 11, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1777618 ≠ iter k 15998561 ∧
    iter k 28451602 ≠ iter k 256064417 ∧
    iter k 56882962 ≠ iter k 511946657 ∧
    iter k 113819410 ≠ iter k 1024374689 ∧
    iter k 227544850 ≠ iter k 2047903649 ∧
    iter k 1820290834 ≠ iter k 16382617505 ∧
    iter k 3641077522 ≠ iter k 32769697697 ∧
    iter k 116508618514 ≠ iter k 1048577566625 ∧
    iter k 233114464018 ≠ iter k 2098030176161 ∧
    iter k 402834482032402 ≠ iter k 3625510338291617 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1543
