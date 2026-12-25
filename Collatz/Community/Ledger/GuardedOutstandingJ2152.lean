set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2152.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2152, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2152 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2152.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2152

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










/-- Cell 0 at j = 2152: u = 0 + 2152*2 = 4304, B = 2479186, arrivals 199/199. -/
theorem cell0_arrivals :
    iter 199 2479186 = 1 ∧ iter 199 22312673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2479186 ↔ P 22312673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 2547308. -/
theorem cell0_meet : iter 38 2479186 = iter 38 22312673 := by
  decide +kernel
/-- Cell 1 at j = 2152: u = 1 + 2152*4 = 8609, B = 4958866, arrivals 97/97. -/
theorem cell1_arrivals :
    iter 97 4958866 = 1 ∧ iter 97 44629793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4958866 ↔ P 44629793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 1413713. -/
theorem cell1_meet : iter 24 4958866 = iter 24 44629793 := by
  decide +kernel
/-- Cell 2 at j = 2152: u = 7 + 2152*8 = 17223, B = 9920530, arrivals 117/212. -/
theorem cell2_arrivals :
    iter 117 9920530 = 1 ∧ iter 212 89284769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9920530 ↔ P 89284769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9920530 ≠ iter k 89284769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2152: u = 11 + 2152*16 = 34443, B = 19839250, arrivals 99/156. -/
theorem cell3_arrivals :
    iter 99 19839250 = 1 ∧ iter 156 178553249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19839250 ↔ P 178553249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19839250 ≠ iter k 178553249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2152: u = 19 + 2152*32 = 68883, B = 39676690, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 39676690 = 1 ∧ iter 100 357090209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39676690 ↔ P 357090209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 1273961. -/
theorem cell4_meet : iter 43 39676690 = iter 43 357090209 := by
  decide +kernel
/-- Cell 5 at j = 2152: u = 3 + 2152*64 = 137731, B = 79333138, arrivals 101/150. -/
theorem cell5_arrivals :
    iter 101 79333138 = 1 ∧ iter 150 713998241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79333138 ↔ P 713998241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79333138 ≠ iter k 713998241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2152: u = 99 + 2152*128 = 275555, B = 158719762, arrivals 83/178. -/
theorem cell6_arrivals :
    iter 83 158719762 = 1 ∧ iter 178 1428477857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158719762 ↔ P 1428477857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 158719762 ≠ iter k 1428477857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2152: u = 35 + 2152*256 = 550947, B = 317345554, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 317345554 = 1 ∧ iter 122 2856109985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317345554 ↔ P 2856109985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31770389. -/
theorem cell7_meet : iter 16 317345554 = iter 16 2856109985 := by
  decide +kernel
/-- Cell 8 at j = 2152: u = 419 + 2152*512 = 1102243, B = 634892050, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 634892050 = 1 ∧ iter 104 5714028449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634892050 ↔ P 5714028449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 47670671. -/
theorem cell8_meet : iter 18 634892050 = iter 18 5714028449 := by
  decide +kernel
/-- Cell 9 at j = 2152: u = 675 + 2152*1024 = 2204323, B = 1269690130, arrivals 105/162. -/
theorem cell9_arrivals :
    iter 105 1269690130 = 1 ∧ iter 162 11427211169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1269690130 ↔ P 11427211169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1269690130 ≠ iter k 11427211169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2152: u = 163 + 2152*2048 = 4407459, B = 2538696466, arrivals 125/133. -/
theorem cell10_arrivals :
    iter 125 2538696466 = 1 ∧ iter 133 22848268193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2538696466 ↔ P 22848268193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 2538696466 = iter 132 22848268193 := by
  decide +kernel
/-- Cell 11 at j = 2152: u = 1187 + 2152*4096 = 8815779, B = 5077888786, arrivals 107/218. -/
theorem cell11_arrivals :
    iter 107 5077888786 = 1 ∧ iter 218 45700999073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5077888786 ↔ P 45700999073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5077888786 ≠ iter k 45700999073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2152: u = 7331 + 2152*8192 = 17636515, B = 10158632722, arrivals 108/154. -/
theorem cell12_arrivals :
    iter 108 10158632722 = 1 ∧ iter 154 91427694497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10158632722 ↔ P 91427694497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10158632722 = iter 153 91427694497 := by
  decide +kernel
/-- Cell 13 at j = 2152: u = 3235 + 2152*16384 = 35261603, B = 20310683410, arrivals 139/239. -/
theorem cell13_arrivals :
    iter 139 20310683410 = 1 ∧ iter 239 182796150689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20310683410 ↔ P 182796150689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 238, value 2. -/
theorem cell13_meet : iter 238 20310683410 = iter 238 182796150689 := by
  decide +kernel
/-- Cell 14 at j = 2152: u = 11427 + 2152*32768 = 70528163, B = 40624221970, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 40624221970 = 1 ∧ iter 110 365617997729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40624221970 ↔ P 365617997729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 90480035. -/
theorem cell14_meet : iter 31 40624221970 = iter 31 365617997729 := by
  decide +kernel
/-- Cell 16 at j = 2152: u = 27811 + 2152*131072 = 282094755, B = 162486578962, arrivals 142/253. -/
theorem cell16_arrivals :
    iter 142 162486578962 = 1 ∧ iter 253 1462379210657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162486578962 ↔ P 1462379210657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 162486578962 ≠ iter k 1462379210657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2152: u = 224419 + 2152*262144 = 564358307, B = 325070384914, arrivals 116/216. -/
theorem cell17_arrivals :
    iter 116 325070384914 = 1 ∧ iter 216 2925633464225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325070384914 ↔ P 2925633464225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 325070384914 = iter 215 2925633464225 := by
  decide +kernel
/-- Cell 18 at j = 2152: u = 93347 + 2152*524288 = 1128361123, B = 649936006930, arrivals 225/225. -/
theorem cell18_arrivals :
    iter 225 649936006930 = 1 ∧ iter 225 5849424062369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649936006930 ↔ P 5849424062369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 3268070. -/
theorem cell18_meet : iter 81 649936006930 = iter 81 5849424062369 := by
  decide +kernel
/-- Cell 28 at j = 2152: u = 409824419 + 2152*452984832 = 975233182883, B = 561734313340690, arrivals 260/133. -/
theorem cell28_arrivals :
    iter 260 561734313340690 = 1 ∧ iter 133 5055608820066209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561734313340690 ↔ P 5055608820066209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 561734313340690 ≠ iter k 5055608820066209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2152: [2, 3, 5, 6, 9, 11, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9920530 ≠ iter k 89284769 ∧
    iter k 19839250 ≠ iter k 178553249 ∧
    iter k 79333138 ≠ iter k 713998241 ∧
    iter k 158719762 ≠ iter k 1428477857 ∧
    iter k 1269690130 ≠ iter k 11427211169 ∧
    iter k 5077888786 ≠ iter k 45700999073 ∧
    iter k 162486578962 ≠ iter k 1462379210657 ∧
    iter k 561734313340690 ≠ iter k 5055608820066209 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2152
