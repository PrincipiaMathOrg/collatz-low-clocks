set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2974.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2974, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2974 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2974.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2974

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










/-- Cell 0 at j = 2974: u = 0 + 2974*2 = 5948, B = 3426130, arrivals 106/182. -/
theorem cell0_arrivals :
    iter 106 3426130 = 1 ∧ iter 182 30835169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3426130 ↔ P 30835169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3426130 = iter 181 30835169 := by
  decide +kernel
/-- Cell 1 at j = 2974: u = 1 + 2974*4 = 11897, B = 6852754, arrivals 183/145. -/
theorem cell1_arrivals :
    iter 183 6852754 = 1 ∧ iter 145 61674785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6852754 ↔ P 61674785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 6852754 = iter 182 61674785 := by
  decide +kernel
/-- Cell 2 at j = 2974: u = 7 + 2974*8 = 23799, B = 13708306, arrivals 165/192. -/
theorem cell2_arrivals :
    iter 165 13708306 = 1 ∧ iter 192 123374753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13708306 ↔ P 123374753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13708306 ≠ iter k 123374753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2974: u = 11 + 2974*16 = 47595, B = 27414802, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 27414802 = 1 ∧ iter 128 246733217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27414802 ↔ P 246733217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 782444. -/
theorem cell3_meet : iter 40 27414802 = iter 40 246733217 := by
  decide +kernel
/-- Cell 4 at j = 2974: u = 19 + 2974*32 = 95187, B = 54827794, arrivals 129/186. -/
theorem cell4_arrivals :
    iter 129 54827794 = 1 ∧ iter 186 493450145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54827794 ↔ P 493450145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54827794 ≠ iter k 493450145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2974: u = 3 + 2974*64 = 190339, B = 109635346, arrivals 149/130. -/
theorem cell5_arrivals :
    iter 149 109635346 = 1 ∧ iter 130 986718113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109635346 ↔ P 986718113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109635346 ≠ iter k 986718113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2974: u = 99 + 2974*128 = 380771, B = 219324178, arrivals 131/242. -/
theorem cell6_arrivals :
    iter 131 219324178 = 1 ∧ iter 242 1973917601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219324178 ↔ P 1973917601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219324178 ≠ iter k 1973917601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2974: u = 35 + 2974*256 = 761379, B = 438554386, arrivals 189/94. -/
theorem cell7_arrivals :
    iter 189 438554386 = 1 ∧ iter 94 3946989473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438554386 ↔ P 3946989473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 438554386 ≠ iter k 3946989473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2974: u = 419 + 2974*512 = 1523107, B = 877309714, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 877309714 = 1 ∧ iter 114 7895787425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877309714 ↔ P 7895787425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 98808788. -/
theorem cell8_meet : iter 19 877309714 = iter 19 7895787425 := by
  decide +kernel
/-- Cell 9 at j = 2974: u = 675 + 2974*1024 = 3046051, B = 1754525458, arrivals 153/134. -/
theorem cell9_arrivals :
    iter 153 1754525458 = 1 ∧ iter 134 15790729121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1754525458 ↔ P 15790729121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1754525458 ≠ iter k 15790729121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2974: u = 163 + 2974*2048 = 6090915, B = 3508367122, arrivals 211/116. -/
theorem cell10_arrivals :
    iter 211 3508367122 = 1 ∧ iter 116 31575304097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3508367122 ↔ P 31575304097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3508367122 ≠ iter k 31575304097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2974: u = 1187 + 2974*4096 = 12182691, B = 7017230098, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7017230098 = 1 ∧ iter 163 63155070881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7017230098 ↔ P 63155070881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 83355095. -/
theorem cell11_meet : iter 27 7017230098 = iter 27 63155070881 := by
  decide +kernel
/-- Cell 12 at j = 2974: u = 7331 + 2974*8192 = 24370339, B = 14037315346, arrivals 99/156. -/
theorem cell12_arrivals :
    iter 99 14037315346 = 1 ∧ iter 156 126335838113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14037315346 ↔ P 126335838113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14037315346 ≠ iter k 126335838113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2974: u = 3235 + 2974*16384 = 48729251, B = 28068048658, arrivals 119/203. -/
theorem cell13_arrivals :
    iter 119 28068048658 = 1 ∧ iter 203 252612437921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28068048658 ↔ P 252612437921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 28068048658 = iter 202 252612437921 := by
  decide +kernel
/-- Cell 14 at j = 2974: u = 11427 + 2974*32768 = 97463459, B = 56138952466, arrivals 120/169. -/
theorem cell14_arrivals :
    iter 120 56138952466 = 1 ∧ iter 169 505250572193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56138952466 ↔ P 505250572193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56138952466 ≠ iter k 505250572193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2974: u = 27811 + 2974*131072 = 389835939, B = 224545500946, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 224545500946 = 1 ∧ iter 198 2020909508513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224545500946 ↔ P 2020909508513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 3387242. -/
theorem cell16_meet : iter 81 224545500946 = iter 81 2020909508513 := by
  decide +kernel
/-- Cell 17 at j = 2974: u = 224419 + 2974*262144 = 779840675, B = 449188228882, arrivals 161/253. -/
theorem cell17_arrivals :
    iter 161 449188228882 = 1 ∧ iter 253 4042694059937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449188228882 ↔ P 4042694059937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 449188228882 = iter 252 4042694059937 := by
  decide +kernel
/-- Cell 18 at j = 2974: u = 93347 + 2974*524288 = 1559325859, B = 898171694866, arrivals 219/246. -/
theorem cell18_arrivals :
    iter 219 898171694866 = 1 ∧ iter 246 8083545253793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898171694866 ↔ P 8083545253793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 898171694866 ≠ iter k 8083545253793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2974: u = 409824419 + 2974*452984832 = 1347586714787, B = 776209947717394, arrivals 194/251. -/
theorem cell28_arrivals :
    iter 194 776209947717394 = 1 ∧ iter 251 6985889529456545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776209947717394 ↔ P 6985889529456545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 776209947717394 ≠ iter k 6985889529456545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2974: [2, 4, 5, 6, 7, 9, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13708306 ≠ iter k 123374753 ∧
    iter k 54827794 ≠ iter k 493450145 ∧
    iter k 109635346 ≠ iter k 986718113 ∧
    iter k 219324178 ≠ iter k 1973917601 ∧
    iter k 438554386 ≠ iter k 3946989473 ∧
    iter k 1754525458 ≠ iter k 15790729121 ∧
    iter k 3508367122 ≠ iter k 31575304097 ∧
    iter k 14037315346 ≠ iter k 126335838113 ∧
    iter k 56138952466 ≠ iter k 505250572193 ∧
    iter k 898171694866 ≠ iter k 8083545253793 ∧
    iter k 776209947717394 ≠ iter k 6985889529456545 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2974
