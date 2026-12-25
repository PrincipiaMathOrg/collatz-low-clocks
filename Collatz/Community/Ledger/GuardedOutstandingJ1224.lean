set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1224.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1224, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1224 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1224.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1224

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










/-- Cell 0 at j = 1224: u = 0 + 1224*2 = 2448, B = 1410130, arrivals 138/119. -/
theorem cell0_arrivals :
    iter 138 1410130 = 1 ∧ iter 119 12691169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1410130 ↔ P 12691169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1410130 ≠ iter k 12691169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1224: u = 1 + 1224*4 = 4897, B = 2820754, arrivals 120/55. -/
theorem cell1_arrivals :
    iter 120 2820754 = 1 ∧ iter 55 25386785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2820754 ↔ P 25386785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2820754 ≠ iter k 25386785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1224: u = 7 + 1224*8 = 9799, B = 5644306, arrivals 105/197. -/
theorem cell2_arrivals :
    iter 105 5644306 = 1 ∧ iter 197 50798753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5644306 ↔ P 50798753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 5644306 = iter 196 50798753 := by
  decide +kernel
/-- Cell 3 at j = 1224: u = 11 + 1224*16 = 19595, B = 11286802, arrivals 141/122. -/
theorem cell3_arrivals :
    iter 141 11286802 = 1 ∧ iter 122 101581217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11286802 ↔ P 101581217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11286802 ≠ iter k 101581217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1224: u = 19 + 1224*32 = 39187, B = 22571794, arrivals 107/104. -/
theorem cell4_arrivals :
    iter 107 22571794 = 1 ∧ iter 104 203146145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22571794 ↔ P 203146145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22571794 ≠ iter k 203146145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1224: u = 3 + 1224*64 = 78339, B = 45123346, arrivals 97/116. -/
theorem cell5_arrivals :
    iter 97 45123346 = 1 ∧ iter 116 406110113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45123346 ↔ P 406110113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45123346 ≠ iter k 406110113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1224: u = 99 + 1224*128 = 156771, B = 90300178, arrivals 136/182. -/
theorem cell6_arrivals :
    iter 136 90300178 = 1 ∧ iter 182 812701601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90300178 ↔ P 812701601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 90300178 = iter 181 812701601 := by
  decide +kernel
/-- Cell 7 at j = 1224: u = 35 + 1224*256 = 313379, B = 180506386, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 180506386 = 1 ∧ iter 145 1624557473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180506386 ↔ P 1624557473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18071021. -/
theorem cell7_meet : iter 16 180506386 = iter 16 1624557473 := by
  decide +kernel
/-- Cell 8 at j = 1224: u = 419 + 1224*512 = 627107, B = 361213714, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 361213714 = 1 ∧ iter 195 3250923425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361213714 ↔ P 3250923425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 27121619. -/
theorem cell8_meet : iter 18 361213714 = iter 18 3250923425 := by
  decide +kernel
/-- Cell 9 at j = 1224: u = 675 + 1224*1024 = 1254051, B = 722333458, arrivals 128/139. -/
theorem cell9_arrivals :
    iter 128 722333458 = 1 ∧ iter 139 6501001121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722333458 ↔ P 6501001121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 722333458 ≠ iter k 6501001121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1224: u = 163 + 1224*2048 = 2506915, B = 1443983122, arrivals 129/186. -/
theorem cell10_arrivals :
    iter 129 1443983122 = 1 ∧ iter 186 12995848097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1443983122 ↔ P 12995848097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1443983122 ≠ iter k 12995848097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1224: u = 1187 + 1224*4096 = 5014691, B = 2888462098, arrivals 130/122. -/
theorem cell11_arrivals :
    iter 130 2888462098 = 1 ∧ iter 122 25996158881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2888462098 ↔ P 25996158881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 2888462098 = iter 129 25996158881 := by
  decide +kernel
/-- Cell 12 at j = 1224: u = 7331 + 1224*8192 = 10034339, B = 5779779346, arrivals 188/169. -/
theorem cell12_arrivals :
    iter 188 5779779346 = 1 ∧ iter 169 52018014113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5779779346 ↔ P 52018014113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5779779346 ≠ iter k 52018014113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1224: u = 3235 + 1224*16384 = 20057251, B = 11552976658, arrivals 132/151. -/
theorem cell13_arrivals :
    iter 132 11552976658 = 1 ∧ iter 151 103976789921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11552976658 ↔ P 103976789921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11552976658 ≠ iter k 103976789921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1224: u = 11427 + 1224*32768 = 40119459, B = 23108808466, arrivals 133/190. -/
theorem cell14_arrivals :
    iter 133 23108808466 = 1 ∧ iter 190 207979276193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23108808466 ↔ P 207979276193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23108808466 ≠ iter k 207979276193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1224: u = 27811 + 1224*131072 = 160459939, B = 92424924946, arrivals 276/257. -/
theorem cell16_arrivals :
    iter 276 92424924946 = 1 ∧ iter 257 831824324513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92424924946 ↔ P 831824324513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 92424924946 ≠ iter k 831824324513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1224: u = 224419 + 1224*262144 = 321088675, B = 184947076882, arrivals 193/136. -/
theorem cell17_arrivals :
    iter 193 184947076882 = 1 ∧ iter 136 1664523691937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184947076882 ↔ P 1664523691937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 184947076882 ≠ iter k 1664523691937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1224: u = 93347 + 1224*524288 = 641821859, B = 369689390866, arrivals 121/156. -/
theorem cell18_arrivals :
    iter 121 369689390866 = 1 ∧ iter 156 3327204517793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369689390866 ↔ P 3327204517793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 369689390866 ≠ iter k 3327204517793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1224: u = 409824419 + 1224*452984832 = 554863258787, B = 319601237061394, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 319601237061394 = 1 ∧ iter 180 2876411133552545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319601237061394 ↔ P 2876411133552545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 100101062585. -/
theorem cell28_meet : iter 37 319601237061394 = iter 37 2876411133552545 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 1224: [0, 1, 3, 4, 5, 9, 10, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1410130 ≠ iter k 12691169 ∧
    iter k 2820754 ≠ iter k 25386785 ∧
    iter k 11286802 ≠ iter k 101581217 ∧
    iter k 22571794 ≠ iter k 203146145 ∧
    iter k 45123346 ≠ iter k 406110113 ∧
    iter k 722333458 ≠ iter k 6501001121 ∧
    iter k 1443983122 ≠ iter k 12995848097 ∧
    iter k 5779779346 ≠ iter k 52018014113 ∧
    iter k 11552976658 ≠ iter k 103976789921 ∧
    iter k 23108808466 ≠ iter k 207979276193 ∧
    iter k 92424924946 ≠ iter k 831824324513 ∧
    iter k 184947076882 ≠ iter k 1664523691937 ∧
    iter k 369689390866 ≠ iter k 3327204517793 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1224
