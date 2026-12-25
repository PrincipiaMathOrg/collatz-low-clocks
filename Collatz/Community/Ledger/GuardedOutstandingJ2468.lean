set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2468.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2468, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2468 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2468.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2468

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










/-- Cell 0 at j = 2468: u = 0 + 2468*2 = 4936, B = 2843218, arrivals 139/112. -/
theorem cell0_arrivals :
    iter 139 2843218 = 1 ∧ iter 112 25588961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2843218 ↔ P 25588961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2843218 ≠ iter k 25588961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2468: u = 1 + 2468*4 = 9873, B = 5686930, arrivals 132/70. -/
theorem cell1_arrivals :
    iter 132 5686930 = 1 ∧ iter 70 51182369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5686930 ↔ P 51182369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5686930 = iter 131 51182369 := by
  decide +kernel
/-- Cell 2 at j = 2468: u = 7 + 2468*8 = 19751, B = 11376658, arrivals 141/160. -/
theorem cell2_arrivals :
    iter 141 11376658 = 1 ∧ iter 160 102389921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11376658 ↔ P 102389921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11376658 ≠ iter k 102389921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2468: u = 11 + 2468*16 = 39499, B = 22751506, arrivals 123/123. -/
theorem cell3_arrivals :
    iter 123 22751506 = 1 ∧ iter 123 204763553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22751506 ↔ P 204763553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 57, value 292538. -/
theorem cell3_meet : iter 57 22751506 = iter 57 204763553 := by
  decide +kernel
/-- Cell 4 at j = 2468: u = 19 + 2468*32 = 78995, B = 45501202, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 45501202 = 1 ∧ iter 157 409510817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45501202 ↔ P 409510817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 456041. -/
theorem cell4_meet : iter 32 45501202 = iter 32 409510817 := by
  decide +kernel
/-- Cell 5 at j = 2468: u = 3 + 2468*64 = 157955, B = 90982162, arrivals 98/117. -/
theorem cell5_arrivals :
    iter 98 90982162 = 1 ∧ iter 117 818839457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90982162 ↔ P 818839457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90982162 ≠ iter k 818839457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2468: u = 99 + 2468*128 = 316003, B = 182017810, arrivals 118/137. -/
theorem cell6_arrivals :
    iter 118 182017810 = 1 ∧ iter 137 1638160289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182017810 ↔ P 1638160289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 182017810 ≠ iter k 1638160289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2468: u = 35 + 2468*256 = 631843, B = 363941650, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 363941650 = 1 ∧ iter 92 3275474849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363941650 ↔ P 3275474849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36435260. -/
theorem cell7_meet : iter 16 363941650 = iter 16 3275474849 := by
  decide +kernel
/-- Cell 8 at j = 2468: u = 419 + 2468*512 = 1264035, B = 728084242, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 728084242 = 1 ∧ iter 77 6552758177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728084242 ↔ P 6552758177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 144308. -/
theorem cell8_meet : iter 44 728084242 = iter 44 6552758177 := by
  decide +kernel
/-- Cell 9 at j = 2468: u = 675 + 2468*1024 = 2527907, B = 1456074514, arrivals 251/121. -/
theorem cell9_arrivals :
    iter 251 1456074514 = 1 ∧ iter 121 13104670625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1456074514 ↔ P 13104670625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 250, value 2. -/
theorem cell9_meet : iter 250 1456074514 = iter 250 13104670625 := by
  decide +kernel
/-- Cell 10 at j = 2468: u = 163 + 2468*2048 = 5054627, B = 2911465234, arrivals 179/130. -/
theorem cell10_arrivals :
    iter 179 2911465234 = 1 ∧ iter 130 26203187105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2911465234 ↔ P 26203187105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2911465234 ≠ iter k 26203187105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2468: u = 1187 + 2468*4096 = 10110115, B = 5823426322, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 5823426322 = 1 ∧ iter 131 52410836897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5823426322 ↔ P 52410836897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 92232452. -/
theorem cell11_meet : iter 25 5823426322 = iter 25 52410836897 := by
  decide +kernel
/-- Cell 12 at j = 2468: u = 7331 + 2468*8192 = 20225187, B = 11649707794, arrivals 165/200. -/
theorem cell12_arrivals :
    iter 165 11649707794 = 1 ∧ iter 200 104847370145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11649707794 ↔ P 104847370145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11649707794 ≠ iter k 104847370145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2468: u = 3235 + 2468*16384 = 40438947, B = 23292833554, arrivals 163/217. -/
theorem cell13_arrivals :
    iter 163 23292833554 = 1 ∧ iter 217 209635501985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23292833554 ↔ P 209635501985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 23292833554 = iter 216 209635501985 := by
  decide +kernel
/-- Cell 14 at j = 2468: u = 11427 + 2468*32768 = 80882851, B = 46588522258, arrivals 156/199. -/
theorem cell14_arrivals :
    iter 156 46588522258 = 1 ∧ iter 199 419296700321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46588522258 ↔ P 419296700321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46588522258 ≠ iter k 419296700321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2468: u = 27811 + 2468*131072 = 323513507, B = 186343780114, arrivals 166/185. -/
theorem cell16_arrivals :
    iter 166 186343780114 = 1 ∧ iter 185 1677094021025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186343780114 ↔ P 1677094021025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 186343780114 ≠ iter k 1677094021025 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2468: u = 224419 + 2468*262144 = 647195811, B = 372784787218, arrivals 86/118. -/
theorem cell17_arrivals :
    iter 86 372784787218 = 1 ∧ iter 118 3355063084961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372784787218 ↔ P 3355063084961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 117, value 2. -/
theorem cell17_meet : iter 117 372784787218 = iter 117 3355063084961 := by
  decide +kernel
/-- Cell 18 at j = 2468: u = 93347 + 2468*524288 = 1294036131, B = 745364811538, arrivals 157/168. -/
theorem cell18_arrivals :
    iter 157 745364811538 = 1 ∧ iter 168 6708283303841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745364811538 ↔ P 6708283303841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 745364811538 ≠ iter k 6708283303841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2468: u = 409824419 + 2468*452984832 = 1118376389795, B = 644184800522002, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 644184800522002 = 1 ∧ iter 265 5797663204698017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644184800522002 ↔ P 5797663204698017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 1729497143. -/
theorem cell28_meet : iter 93 644184800522002 = iter 93 5797663204698017 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2468: [0, 2, 5, 6, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2843218 ≠ iter k 25588961 ∧
    iter k 11376658 ≠ iter k 102389921 ∧
    iter k 90982162 ≠ iter k 818839457 ∧
    iter k 182017810 ≠ iter k 1638160289 ∧
    iter k 2911465234 ≠ iter k 26203187105 ∧
    iter k 11649707794 ≠ iter k 104847370145 ∧
    iter k 46588522258 ≠ iter k 419296700321 ∧
    iter k 186343780114 ≠ iter k 1677094021025 ∧
    iter k 745364811538 ≠ iter k 6708283303841 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2468
