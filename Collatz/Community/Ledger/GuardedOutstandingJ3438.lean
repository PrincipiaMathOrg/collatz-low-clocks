set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3438.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3438, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3438 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3438.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3438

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










/-- Cell 0 at j = 3438: u = 0 + 3438*2 = 6876, B = 3960658, arrivals 111/84. -/
theorem cell0_arrivals :
    iter 111 3960658 = 1 ∧ iter 84 35645921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3960658 ↔ P 35645921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3960658 ≠ iter k 35645921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3438: u = 1 + 3438*4 = 13753, B = 7921810, arrivals 69/150. -/
theorem cell1_arrivals :
    iter 69 7921810 = 1 ∧ iter 150 71296289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7921810 ↔ P 71296289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7921810 ≠ iter k 71296289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3438: u = 7 + 3438*8 = 27511, B = 15846418, arrivals 105/208. -/
theorem cell2_arrivals :
    iter 105 15846418 = 1 ∧ iter 208 142617761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15846418 ↔ P 142617761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15846418 ≠ iter k 142617761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3438: u = 11 + 3438*16 = 55019, B = 31691026, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 31691026 = 1 ∧ iter 152 285219233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31691026 ↔ P 285219233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 5447. -/
theorem cell3_meet : iter 87 31691026 = iter 87 285219233 := by
  decide +kernel
/-- Cell 4 at j = 3438: u = 19 + 3438*32 = 110035, B = 63380242, arrivals 126/153. -/
theorem cell4_arrivals :
    iter 126 63380242 = 1 ∧ iter 153 570422177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63380242 ↔ P 570422177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63380242 ≠ iter k 570422177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3438: u = 3 + 3438*64 = 220035, B = 126740242, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 126740242 = 1 ∧ iter 119 1140662177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126740242 ↔ P 1140662177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 7621598. -/
theorem cell5_meet : iter 31 126740242 = iter 31 1140662177 := by
  decide +kernel
/-- Cell 6 at j = 3438: u = 99 + 3438*128 = 440163, B = 253533970, arrivals 155/204. -/
theorem cell6_arrivals :
    iter 155 253533970 = 1 ∧ iter 204 2281805729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253533970 ↔ P 2281805729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 253533970 ≠ iter k 2281805729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3438: u = 35 + 3438*256 = 880163, B = 506973970, arrivals 121/75. -/
theorem cell7_arrivals :
    iter 121 506973970 = 1 ∧ iter 75 4562765729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506973970 ↔ P 4562765729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 506973970 = iter 120 4562765729 := by
  decide +kernel
/-- Cell 8 at j = 3438: u = 419 + 3438*512 = 1760675, B = 1014148882, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1014148882 = 1 ∧ iter 138 9127339937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014148882 ↔ P 9127339937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 114220577. -/
theorem cell8_meet : iter 19 1014148882 = iter 19 9127339937 := by
  decide +kernel
/-- Cell 9 at j = 3438: u = 675 + 3438*1024 = 3521187, B = 2028203794, arrivals 93/158. -/
theorem cell9_arrivals :
    iter 93 2028203794 = 1 ∧ iter 158 18253834145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2028203794 ↔ P 18253834145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2028203794 ≠ iter k 18253834145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3438: u = 163 + 3438*2048 = 7041187, B = 4055723794, arrivals 151/140. -/
theorem cell10_arrivals :
    iter 151 4055723794 = 1 ∧ iter 140 36501514145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4055723794 ↔ P 36501514145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4055723794 ≠ iter k 36501514145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3438: u = 1187 + 3438*4096 = 14083235, B = 8111943442, arrivals 160/122. -/
theorem cell11_arrivals :
    iter 160 8111943442 = 1 ∧ iter 122 73007490977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8111943442 ↔ P 73007490977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8111943442 = iter 159 73007490977 := by
  decide +kernel
/-- Cell 12 at j = 3438: u = 7331 + 3438*8192 = 28171427, B = 16226742034, arrivals 142/161. -/
theorem cell12_arrivals :
    iter 142 16226742034 = 1 ∧ iter 161 146040678305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16226742034 ↔ P 146040678305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16226742034 ≠ iter k 146040678305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3438: u = 3235 + 3438*16384 = 56331427, B = 32446902034, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 32446902034 = 1 ∧ iter 181 292022118305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32446902034 ↔ P 292022118305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 9281567. -/
theorem cell13_meet : iter 72 32446902034 = iter 72 292022118305 := by
  decide +kernel
/-- Cell 14 at j = 3438: u = 11427 + 3438*32768 = 112667811, B = 64896659218, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 64896659218 = 1 ∧ iter 163 584069932961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64896659218 ↔ P 584069932961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 5447. -/
theorem cell14_meet : iter 98 64896659218 = iter 98 584069932961 := by
  decide +kernel
/-- Cell 16 at j = 3438: u = 27811 + 3438*131072 = 450653347, B = 259576327954, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 259576327954 = 1 ∧ iter 184 2336186951585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259576327954 ↔ P 2336186951585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 1668804599. -/
theorem cell16_meet : iter 58 259576327954 = iter 58 2336186951585 := by
  decide +kernel
/-- Cell 17 at j = 3438: u = 224419 + 3438*262144 = 901475491, B = 519249882898, arrivals 82/223. -/
theorem cell17_arrivals :
    iter 82 519249882898 = 1 ∧ iter 223 4673248946081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519249882898 ↔ P 4673248946081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 519249882898 ≠ iter k 4673248946081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3438: u = 93347 + 3438*524288 = 1802595491, B = 1038295002898, arrivals 224/148. -/
theorem cell18_arrivals :
    iter 224 1038295002898 = 1 ∧ iter 148 9344655026081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038295002898 ↔ P 9344655026081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1038295002898 = iter 223 9344655026081 := by
  decide +kernel
/-- Cell 28 at j = 3438: u = 409824419 + 3438*452984832 = 1557771676835, B = 897276485857042, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 897276485857042 = 1 ∧ iter 191 8075488372713377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897276485857042 ↔ P 8075488372713377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 25436045. -/
theorem cell28_meet : iter 117 897276485857042 = iter 117 8075488372713377 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3438: [0, 1, 2, 4, 6, 9, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3960658 ≠ iter k 35645921 ∧
    iter k 7921810 ≠ iter k 71296289 ∧
    iter k 15846418 ≠ iter k 142617761 ∧
    iter k 63380242 ≠ iter k 570422177 ∧
    iter k 253533970 ≠ iter k 2281805729 ∧
    iter k 2028203794 ≠ iter k 18253834145 ∧
    iter k 4055723794 ≠ iter k 36501514145 ∧
    iter k 16226742034 ≠ iter k 146040678305 ∧
    iter k 519249882898 ≠ iter k 4673248946081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3438
