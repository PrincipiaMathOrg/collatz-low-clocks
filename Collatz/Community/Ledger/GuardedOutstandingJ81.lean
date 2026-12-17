set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 81.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 81, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 81 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 81.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ81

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










/-- Cell 0 at j = 81: u = 0 + 81*2 = 162, B = 93394, arrivals 88/161. -/
theorem cell0_arrivals :
    iter 88 93394 = 1 ∧ iter 161 840545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93394 ↔ P 840545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 93394 ≠ iter k 840545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 81: u = 1 + 81*4 = 325, B = 187282, arrivals 51/135. -/
theorem cell1_arrivals :
    iter 51 187282 = 1 ∧ iter 135 1685537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187282 ↔ P 1685537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 187282 = iter 134 1685537 := by
  decide +kernel
/-- Cell 2 at j = 81: u = 7 + 81*8 = 655, B = 377362, arrivals 163/60. -/
theorem cell2_arrivals :
    iter 163 377362 = 1 ∧ iter 60 3396257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377362 ↔ P 3396257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 377362 ≠ iter k 3396257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 81: u = 11 + 81*16 = 1307, B = 752914, arrivals 107/80. -/
theorem cell3_arrivals :
    iter 107 752914 = 1 ∧ iter 80 6776225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752914 ↔ P 6776225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 752914 ≠ iter k 6776225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 81: u = 19 + 81*32 = 2611, B = 1504018, arrivals 119/119. -/
theorem cell4_arrivals :
    iter 119 1504018 = 1 ∧ iter 119 13536161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1504018 ↔ P 13536161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 398. -/
theorem cell4_meet : iter 42 1504018 = iter 42 13536161 := by
  decide +kernel
/-- Cell 5 at j = 81: u = 3 + 81*64 = 5187, B = 2987794, arrivals 139/82. -/
theorem cell5_arrivals :
    iter 139 2987794 = 1 ∧ iter 82 26890145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2987794 ↔ P 26890145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2987794 ≠ iter k 26890145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 81: u = 99 + 81*128 = 10467, B = 6029074, arrivals 129/121. -/
theorem cell6_arrivals :
    iter 129 6029074 = 1 ∧ iter 121 54261665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6029074 ↔ P 54261665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 6029074 = iter 128 54261665 := by
  decide +kernel
/-- Cell 7 at j = 81: u = 35 + 81*256 = 20771, B = 11964178, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 11964178 = 1 ∧ iter 95 107677601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11964178 ↔ P 107677601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1796654. -/
theorem cell7_meet : iter 17 11964178 = iter 17 107677601 := by
  decide +kernel
/-- Cell 8 at j = 81: u = 419 + 81*512 = 41891, B = 24129298, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 24129298 = 1 ∧ iter 169 217163681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24129298 ↔ P 217163681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 1632413. -/
theorem cell8_meet : iter 34 24129298 = iter 34 217163681 := by
  decide +kernel
/-- Cell 9 at j = 81: u = 675 + 81*1024 = 83619, B = 48164626, arrivals 105/94. -/
theorem cell9_arrivals :
    iter 105 48164626 = 1 ∧ iter 94 433481633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48164626 ↔ P 433481633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 48164626 ≠ iter k 433481633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 81: u = 163 + 81*2048 = 166051, B = 95645458, arrivals 98/87. -/
theorem cell10_arrivals :
    iter 98 95645458 = 1 ∧ iter 87 860809121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95645458 ↔ P 860809121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 95645458 ≠ iter k 860809121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 81: u = 1187 + 81*4096 = 332963, B = 191786770, arrivals 183/145. -/
theorem cell11_arrivals :
    iter 183 191786770 = 1 ∧ iter 145 1726080929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191786770 ↔ P 1726080929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 191786770 = iter 182 1726080929 := by
  decide +kernel
/-- Cell 12 at j = 81: u = 7331 + 81*8192 = 670883, B = 386428690, arrivals 70/173. -/
theorem cell12_arrivals :
    iter 70 386428690 = 1 ∧ iter 173 3477858209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386428690 ↔ P 3477858209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 386428690 ≠ iter k 3477858209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 81: u = 3235 + 81*16384 = 1330339, B = 766275346, arrivals 85/166. -/
theorem cell13_arrivals :
    iter 85 766275346 = 1 ∧ iter 166 6896478113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766275346 ↔ P 6896478113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 766275346 ≠ iter k 6896478113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 81: u = 11427 + 81*32768 = 2665635, B = 1535405842, arrivals 102/118. -/
theorem cell14_arrivals :
    iter 102 1535405842 = 1 ∧ iter 118 13818652577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1535405842 ↔ P 13818652577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 2. -/
theorem cell14_meet : iter 117 1535405842 = iter 117 13818652577 := by
  decide +kernel
/-- Cell 16 at j = 81: u = 27811 + 81*131072 = 10644643, B = 6131314450, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 6131314450 = 1 ∧ iter 120 55181830049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6131314450 ↔ P 55181830049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 23358800. -/
theorem cell16_meet : iter 54 6131314450 = iter 54 55181830049 := by
  decide +kernel
/-- Cell 17 at j = 81: u = 224419 + 81*262144 = 21458083, B = 12359855890, arrivals 178/159. -/
theorem cell17_arrivals :
    iter 178 12359855890 = 1 ∧ iter 159 111238703009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12359855890 ↔ P 111238703009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 12359855890 ≠ iter k 111238703009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 81: u = 93347 + 81*524288 = 42560675, B = 24514948882, arrivals 122/90. -/
theorem cell18_arrivals :
    iter 122 24514948882 = 1 ∧ iter 90 220634539937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24514948882 ↔ P 220634539937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 2. -/
theorem cell18_meet : iter 121 24514948882 = iter 121 220634539937 := by
  decide +kernel
/-- Cell 28 at j = 81: u = 409824419 + 81*452984832 = 37101595811, B = 21370519187218, arrivals 111/249. -/
theorem cell28_arrivals :
    iter 111 21370519187218 = 1 ∧ iter 249 192334672684961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21370519187218 ↔ P 192334672684961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 21370519187218 = iter 248 192334672684961 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 81: [0, 2, 3, 5, 9, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 93394 ≠ iter k 840545 ∧
    iter k 377362 ≠ iter k 3396257 ∧
    iter k 752914 ≠ iter k 6776225 ∧
    iter k 2987794 ≠ iter k 26890145 ∧
    iter k 48164626 ≠ iter k 433481633 ∧
    iter k 95645458 ≠ iter k 860809121 ∧
    iter k 386428690 ≠ iter k 3477858209 ∧
    iter k 766275346 ≠ iter k 6896478113 ∧
    iter k 12359855890 ≠ iter k 111238703009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ81
