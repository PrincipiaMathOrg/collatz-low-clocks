set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 920.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 920, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 920 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 920.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ920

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










/-- Cell 0 at j = 920: u = 0 + 920*2 = 1840, B = 1059922, arrivals 174/193. -/
theorem cell0_arrivals :
    iter 174 1059922 = 1 ∧ iter 193 9539297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059922 ↔ P 9539297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1059922 ≠ iter k 9539297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 920: u = 1 + 920*4 = 3681, B = 2120338, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 2120338 = 1 ∧ iter 72 19083041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2120338 ↔ P 19083041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 200. -/
theorem cell1_meet : iter 53 2120338 = iter 53 19083041 := by
  decide +kernel
/-- Cell 2 at j = 920: u = 7 + 920*8 = 7367, B = 4243474, arrivals 54/138. -/
theorem cell2_arrivals :
    iter 54 4243474 = 1 ∧ iter 138 38191265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4243474 ↔ P 38191265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 4243474 = iter 137 38191265 := by
  decide +kernel
/-- Cell 3 at j = 920: u = 11 + 920*16 = 14731, B = 8485138, arrivals 74/150. -/
theorem cell3_arrivals :
    iter 74 8485138 = 1 ∧ iter 150 76366241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8485138 ↔ P 76366241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 8485138 = iter 149 76366241 := by
  decide +kernel
/-- Cell 4 at j = 920: u = 19 + 920*32 = 29459, B = 16968466, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 16968466 = 1 ∧ iter 132 152716193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16968466 ↔ P 152716193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 340139. -/
theorem cell4_meet : iter 31 16968466 = iter 31 152716193 := by
  decide +kernel
/-- Cell 5 at j = 920: u = 3 + 920*64 = 58883, B = 33916690, arrivals 114/160. -/
theorem cell5_arrivals :
    iter 114 33916690 = 1 ∧ iter 160 305250209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33916690 ↔ P 305250209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 33916690 = iter 159 305250209 := by
  decide +kernel
/-- Cell 6 at j = 920: u = 99 + 920*128 = 117859, B = 67886866, arrivals 77/80. -/
theorem cell6_arrivals :
    iter 77 67886866 = 1 ∧ iter 80 610981793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67886866 ↔ P 610981793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 67886866 ≠ iter k 610981793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 920: u = 35 + 920*256 = 235555, B = 135679762, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 135679762 = 1 ∧ iter 181 1221117857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135679762 ↔ P 1221117857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13583297. -/
theorem cell7_meet : iter 16 135679762 = iter 16 1221117857 := by
  decide +kernel
/-- Cell 8 at j = 920: u = 419 + 920*512 = 471459, B = 271560466, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 271560466 = 1 ∧ iter 117 2444044193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271560466 ↔ P 2444044193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 20390033. -/
theorem cell8_meet : iter 18 271560466 = iter 18 2444044193 := by
  decide +kernel
/-- Cell 9 at j = 920: u = 675 + 920*1024 = 942755, B = 543026962, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 543026962 = 1 ∧ iter 156 4887242657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543026962 ↔ P 4887242657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 12900836. -/
theorem cell9_meet : iter 26 543026962 = iter 26 4887242657 := by
  decide +kernel
/-- Cell 10 at j = 920: u = 163 + 920*2048 = 1884323, B = 1085370130, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 1085370130 = 1 ∧ iter 184 9768331169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085370130 ↔ P 9768331169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 38810. -/
theorem cell10_meet : iter 75 1085370130 = iter 75 9768331169 := by
  decide +kernel
/-- Cell 11 at j = 920: u = 1187 + 920*4096 = 3769507, B = 2171236114, arrivals 82/82. -/
theorem cell11_arrivals :
    iter 82 2171236114 = 1 ∧ iter 82 19541125025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2171236114 ↔ P 19541125025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 9671744. -/
theorem cell11_meet : iter 30 2171236114 = iter 30 19541125025 := by
  decide +kernel
/-- Cell 12 at j = 920: u = 7331 + 920*8192 = 7543971, B = 4345327378, arrivals 159/148. -/
theorem cell12_arrivals :
    iter 159 4345327378 = 1 ∧ iter 148 39107946401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4345327378 ↔ P 39107946401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4345327378 ≠ iter k 39107946401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 920: u = 3235 + 920*16384 = 15076515, B = 8684072722, arrivals 187/168. -/
theorem cell13_arrivals :
    iter 187 8684072722 = 1 ∧ iter 168 78156654497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8684072722 ↔ P 78156654497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8684072722 ≠ iter k 78156654497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 920: u = 11427 + 920*32768 = 30157987, B = 17371000594, arrivals 85/169. -/
theorem cell14_arrivals :
    iter 85 17371000594 = 1 ∧ iter 169 156339005345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17371000594 ↔ P 156339005345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 17371000594 = iter 168 156339005345 := by
  decide +kernel
/-- Cell 16 at j = 920: u = 27811 + 920*131072 = 120614051, B = 69473693458, arrivals 190/171. -/
theorem cell16_arrivals :
    iter 190 69473693458 = 1 ∧ iter 171 625263241121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69473693458 ↔ P 625263241121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69473693458 ≠ iter k 625263241121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 920: u = 224419 + 920*262144 = 241396899, B = 139044613906, arrivals 126/251. -/
theorem cell17_arrivals :
    iter 126 139044613906 = 1 ∧ iter 251 1251401525153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139044613906 ↔ P 1251401525153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 139044613906 ≠ iter k 1251401525153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 920: u = 93347 + 920*524288 = 482438307, B = 277884464914, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 277884464914 = 1 ∧ iter 192 2500960184225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277884464914 ↔ P 2500960184225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 6884615. -/
theorem cell18_meet : iter 47 277884464914 = iter 47 2500960184225 := by
  decide +kernel
/-- Cell 28 at j = 920: u = 409824419 + 920*452984832 = 417155869859, B = 240281781038866, arrivals 159/205. -/
theorem cell28_arrivals :
    iter 159 240281781038866 = 1 ∧ iter 205 2162536029349793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240281781038866 ↔ P 2162536029349793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 240281781038866 = iter 204 2162536029349793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 920: [0, 6, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1059922 ≠ iter k 9539297 ∧
    iter k 67886866 ≠ iter k 610981793 ∧
    iter k 4345327378 ≠ iter k 39107946401 ∧
    iter k 8684072722 ≠ iter k 78156654497 ∧
    iter k 69473693458 ≠ iter k 625263241121 ∧
    iter k 139044613906 ≠ iter k 1251401525153 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ920
