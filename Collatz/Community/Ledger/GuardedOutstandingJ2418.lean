set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2418.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2418, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2418 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2418.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2418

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










/-- Cell 0 at j = 2418: u = 0 + 2418*2 = 4836, B = 2785618, arrivals 131/93. -/
theorem cell0_arrivals :
    iter 131 2785618 = 1 ∧ iter 93 25070561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2785618 ↔ P 25070561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2785618 = iter 130 25070561 := by
  decide +kernel
/-- Cell 1 at j = 2418: u = 1 + 2418*4 = 9673, B = 5571730, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5571730 = 1 ∧ iter 94 50145569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5571730 ↔ P 50145569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 38. -/
theorem cell1_meet : iter 79 5571730 = iter 79 50145569 := by
  decide +kernel
/-- Cell 2 at j = 2418: u = 7 + 2418*8 = 19351, B = 11146258, arrivals 95/125. -/
theorem cell2_arrivals :
    iter 95 11146258 = 1 ∧ iter 125 100316321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11146258 ↔ P 100316321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 11146258 = iter 124 100316321 := by
  decide +kernel
/-- Cell 3 at j = 2418: u = 11 + 2418*16 = 38699, B = 22290706, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 22290706 = 1 ∧ iter 126 200616353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22290706 ↔ P 200616353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 85, value 1703. -/
theorem cell3_meet : iter 85 22290706 = iter 85 200616353 := by
  decide +kernel
/-- Cell 4 at j = 2418: u = 19 + 2418*32 = 77395, B = 44579602, arrivals 97/124. -/
theorem cell4_arrivals :
    iter 97 44579602 = 1 ∧ iter 124 401216417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44579602 ↔ P 401216417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44579602 ≠ iter k 401216417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2418: u = 3 + 2418*64 = 154755, B = 89138962, arrivals 155/98. -/
theorem cell5_arrivals :
    iter 155 89138962 = 1 ∧ iter 98 802250657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89138962 ↔ P 802250657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89138962 ≠ iter k 802250657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2418: u = 99 + 2418*128 = 309603, B = 178331410, arrivals 110/148. -/
theorem cell6_arrivals :
    iter 110 178331410 = 1 ∧ iter 148 1604982689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178331410 ↔ P 1604982689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 178331410 = iter 147 1604982689 := by
  decide +kernel
/-- Cell 7 at j = 2418: u = 35 + 2418*256 = 619043, B = 356568850, arrivals 130/203. -/
theorem cell7_arrivals :
    iter 130 356568850 = 1 ∧ iter 203 3209119649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356568850 ↔ P 3209119649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 356568850 ≠ iter k 3209119649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2418: u = 419 + 2418*512 = 1238435, B = 713338642, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 713338642 = 1 ∧ iter 158 6420047777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713338642 ↔ P 6420047777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 120511820. -/
theorem cell8_meet : iter 20 713338642 = iter 20 6420047777 := by
  decide +kernel
/-- Cell 9 at j = 2418: u = 675 + 2418*1024 = 2476707, B = 1426583314, arrivals 213/121. -/
theorem cell9_arrivals :
    iter 213 1426583314 = 1 ∧ iter 121 12839249825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1426583314 ↔ P 12839249825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 1426583314 = iter 212 12839249825 := by
  decide +kernel
/-- Cell 10 at j = 2418: u = 163 + 2418*2048 = 4952227, B = 2852482834, arrivals 187/187. -/
theorem cell10_arrivals :
    iter 187 2852482834 = 1 ∧ iter 187 25672345505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2852482834 ↔ P 25672345505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 679205. -/
theorem cell10_meet : iter 58 2852482834 = iter 58 25672345505 := by
  decide +kernel
/-- Cell 11 at j = 2418: u = 1187 + 2418*4096 = 9905315, B = 5705461522, arrivals 104/131. -/
theorem cell11_arrivals :
    iter 104 5705461522 = 1 ∧ iter 131 51349153697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5705461522 ↔ P 51349153697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5705461522 ≠ iter k 51349153697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2418: u = 7331 + 2418*8192 = 19815587, B = 11413778194, arrivals 89/154. -/
theorem cell12_arrivals :
    iter 89 11413778194 = 1 ∧ iter 154 102724003745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11413778194 ↔ P 102724003745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11413778194 ≠ iter k 102724003745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2418: u = 3235 + 2418*16384 = 39619747, B = 22820974354, arrivals 193/209. -/
theorem cell13_arrivals :
    iter 193 22820974354 = 1 ∧ iter 209 205388769185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22820974354 ↔ P 205388769185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 22820974354 = iter 208 205388769185 := by
  decide +kernel
/-- Cell 14 at j = 2418: u = 11427 + 2418*32768 = 79244451, B = 45644803858, arrivals 107/156. -/
theorem cell14_arrivals :
    iter 107 45644803858 = 1 ∧ iter 156 410803234721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45644803858 ↔ P 410803234721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45644803858 ≠ iter k 410803234721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2418: u = 27811 + 2418*131072 = 316959907, B = 182568906514, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 182568906514 = 1 ∧ iter 212 1643120158625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182568906514 ↔ P 1643120158625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 3392372. -/
theorem cell16_meet : iter 49 182568906514 = iter 49 1643120158625 := by
  decide +kernel
/-- Cell 17 at j = 2418: u = 224419 + 2418*262144 = 634088611, B = 365235040018, arrivals 140/221. -/
theorem cell17_arrivals :
    iter 140 365235040018 = 1 ∧ iter 221 3287115360161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365235040018 ↔ P 3287115360161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 365235040018 ≠ iter k 3287115360161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2418: u = 93347 + 2418*524288 = 1267821731, B = 730265317138, arrivals 195/195. -/
theorem cell18_arrivals :
    iter 195 730265317138 = 1 ∧ iter 195 6572387854241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730265317138 ↔ P 6572387854241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 123789809. -/
theorem cell18_meet : iter 68 730265317138 = iter 68 6572387854241 := by
  decide +kernel
/-- Cell 28 at j = 2418: u = 409824419 + 2418*452984832 = 1095727148195, B = 631138837360402, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 631138837360402 = 1 ∧ iter 238 5680249536243617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631138837360402 ↔ P 5680249536243617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 237479701628. -/
theorem cell28_meet : iter 51 631138837360402 = iter 51 5680249536243617 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2418: [4, 5, 7, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 44579602 ≠ iter k 401216417 ∧
    iter k 89138962 ≠ iter k 802250657 ∧
    iter k 356568850 ≠ iter k 3209119649 ∧
    iter k 5705461522 ≠ iter k 51349153697 ∧
    iter k 11413778194 ≠ iter k 102724003745 ∧
    iter k 45644803858 ≠ iter k 410803234721 ∧
    iter k 365235040018 ≠ iter k 3287115360161 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2418
