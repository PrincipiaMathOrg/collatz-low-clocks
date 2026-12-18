set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 370.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 370, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 370 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 370.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ370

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










/-- Cell 0 at j = 370: u = 0 + 370*2 = 740, B = 426322, arrivals 52/76. -/
theorem cell0_arrivals :
    iter 52 426322 = 1 ∧ iter 76 3836897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426322 ↔ P 3836897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 2. -/
theorem cell0_meet : iter 75 426322 = iter 75 3836897 := by
  decide +kernel
/-- Cell 1 at j = 370: u = 1 + 370*4 = 1481, B = 853138, arrivals 53/142. -/
theorem cell1_arrivals :
    iter 53 853138 = 1 ∧ iter 142 7678241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853138 ↔ P 7678241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 853138 ≠ iter k 7678241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 370: u = 7 + 370*8 = 2967, B = 1709074, arrivals 97/162. -/
theorem cell2_arrivals :
    iter 97 1709074 = 1 ∧ iter 162 15381665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1709074 ↔ P 15381665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1709074 ≠ iter k 15381665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 370: u = 11 + 370*16 = 5931, B = 3416338, arrivals 136/106. -/
theorem cell3_arrivals :
    iter 136 3416338 = 1 ∧ iter 106 30747041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3416338 ↔ P 30747041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 3416338 = iter 135 30747041 := by
  decide +kernel
/-- Cell 4 at j = 370: u = 19 + 370*32 = 11859, B = 6830866, arrivals 56/88. -/
theorem cell4_arrivals :
    iter 56 6830866 = 1 ∧ iter 88 61477793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6830866 ↔ P 61477793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 2. -/
theorem cell4_meet : iter 87 6830866 = iter 87 61477793 := by
  decide +kernel
/-- Cell 5 at j = 370: u = 3 + 370*64 = 23683, B = 13641490, arrivals 141/92. -/
theorem cell5_arrivals :
    iter 141 13641490 = 1 ∧ iter 92 122773409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13641490 ↔ P 122773409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13641490 ≠ iter k 122773409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 370: u = 99 + 370*128 = 47459, B = 27336466, arrivals 231/90. -/
theorem cell6_arrivals :
    iter 231 27336466 = 1 ∧ iter 90 246028193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27336466 ↔ P 246028193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 27336466 ≠ iter k 246028193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 370: u = 35 + 370*256 = 94755, B = 54578962, arrivals 186/178. -/
theorem cell7_arrivals :
    iter 186 54578962 = 1 ∧ iter 178 491210657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54578962 ↔ P 491210657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 54578962 = iter 185 491210657 := by
  decide +kernel
/-- Cell 8 at j = 370: u = 419 + 370*512 = 189859, B = 109358866, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 109358866 = 1 ∧ iter 122 984229793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109358866 ↔ P 984229793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 18475148. -/
theorem cell8_meet : iter 20 109358866 = iter 20 984229793 := by
  decide +kernel
/-- Cell 9 at j = 370: u = 675 + 370*1024 = 379555, B = 218623762, arrivals 93/96. -/
theorem cell9_arrivals :
    iter 93 218623762 = 1 ∧ iter 96 1967613857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218623762 ↔ P 1967613857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 218623762 ≠ iter k 1967613857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 370: u = 163 + 370*2048 = 757923, B = 436563730, arrivals 132/86. -/
theorem cell10_arrivals :
    iter 132 436563730 = 1 ∧ iter 86 3929073569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436563730 ↔ P 3929073569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 436563730 = iter 131 3929073569 := by
  decide +kernel
/-- Cell 11 at j = 370: u = 1187 + 370*4096 = 1516707, B = 873623314, arrivals 152/236. -/
theorem cell11_arrivals :
    iter 152 873623314 = 1 ∧ iter 236 7862609825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873623314 ↔ P 7862609825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 873623314 = iter 235 7862609825 := by
  decide +kernel
/-- Cell 12 at j = 370: u = 7331 + 370*8192 = 3038371, B = 1750101778, arrivals 96/172. -/
theorem cell12_arrivals :
    iter 96 1750101778 = 1 ∧ iter 172 15750916001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1750101778 ↔ P 15750916001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 1750101778 = iter 171 15750916001 := by
  decide +kernel
/-- Cell 13 at j = 370: u = 3235 + 370*16384 = 6065315, B = 3493621522, arrivals 81/135. -/
theorem cell13_arrivals :
    iter 81 3493621522 = 1 ∧ iter 135 31442593697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3493621522 ↔ P 31442593697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 3493621522 = iter 134 31442593697 := by
  decide +kernel
/-- Cell 14 at j = 370: u = 11427 + 370*32768 = 12135587, B = 6990098194, arrivals 155/98. -/
theorem cell14_arrivals :
    iter 155 6990098194 = 1 ∧ iter 98 62910883745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6990098194 ↔ P 62910883745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6990098194 ≠ iter k 62910883745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 370: u = 27811 + 370*131072 = 48524451, B = 27950083858, arrivals 92/103. -/
theorem cell16_arrivals :
    iter 92 27950083858 = 1 ∧ iter 103 251550754721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27950083858 ↔ P 251550754721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 27950083858 ≠ iter k 251550754721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 370: u = 224419 + 370*262144 = 97217699, B = 55997394706, arrivals 120/139. -/
theorem cell17_arrivals :
    iter 120 55997394706 = 1 ∧ iter 139 503976552353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55997394706 ↔ P 503976552353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 55997394706 ≠ iter k 503976552353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 370: u = 93347 + 370*524288 = 194079907, B = 111790026514, arrivals 159/159. -/
theorem cell18_arrivals :
    iter 159 111790026514 = 1 ∧ iter 159 1006110238625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111790026514 ↔ P 1006110238625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 44313734. -/
theorem cell18_meet : iter 43 111790026514 = iter 43 1006110238625 := by
  decide +kernel
/-- Cell 28 at j = 370: u = 409824419 + 370*452984832 = 168014212259, B = 96776186261266, arrivals 145/145. -/
theorem cell28_arrivals :
    iter 145 96776186261266 = 1 ∧ iter 145 870985676351393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96776186261266 ↔ P 870985676351393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 568970984. -/
theorem cell28_meet : iter 57 96776186261266 = iter 57 870985676351393 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 370: [1, 2, 5, 6, 9, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 853138 ≠ iter k 7678241 ∧
    iter k 1709074 ≠ iter k 15381665 ∧
    iter k 13641490 ≠ iter k 122773409 ∧
    iter k 27336466 ≠ iter k 246028193 ∧
    iter k 218623762 ≠ iter k 1967613857 ∧
    iter k 6990098194 ≠ iter k 62910883745 ∧
    iter k 27950083858 ≠ iter k 251550754721 ∧
    iter k 55997394706 ≠ iter k 503976552353 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ370
