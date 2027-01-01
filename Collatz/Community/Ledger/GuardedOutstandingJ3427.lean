set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3427.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3427, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3427 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3427.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3427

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










/-- Cell 0 at j = 3427: u = 0 + 3427*2 = 6854, B = 3947986, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 3947986 = 1 ∧ iter 114 35531873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3947986 ↔ P 35531873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 9893. -/
theorem cell0_meet : iter 34 3947986 = iter 34 35531873 := by
  decide +kernel
/-- Cell 1 at j = 3427: u = 1 + 3427*4 = 13709, B = 7896466, arrivals 58/58. -/
theorem cell1_arrivals :
    iter 58 7896466 = 1 ∧ iter 58 71068193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7896466 ↔ P 71068193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 17588. -/
theorem cell1_meet : iter 31 7896466 = iter 31 71068193 := by
  decide +kernel
/-- Cell 2 at j = 3427: u = 7 + 3427*8 = 27423, B = 15795730, arrivals 97/100. -/
theorem cell2_arrivals :
    iter 97 15795730 = 1 ∧ iter 100 142161569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15795730 ↔ P 142161569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15795730 ≠ iter k 142161569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3427: u = 11 + 3427*16 = 54843, B = 31589650, arrivals 90/201. -/
theorem cell3_arrivals :
    iter 90 31589650 = 1 ∧ iter 201 284306849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31589650 ↔ P 284306849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31589650 ≠ iter k 284306849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3427: u = 19 + 3427*32 = 109683, B = 63177490, arrivals 218/134. -/
theorem cell4_arrivals :
    iter 218 63177490 = 1 ∧ iter 134 568597409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63177490 ↔ P 568597409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 63177490 = iter 217 568597409 := by
  decide +kernel
/-- Cell 5 at j = 3427: u = 3 + 3427*64 = 219331, B = 126334738, arrivals 89/119. -/
theorem cell5_arrivals :
    iter 89 126334738 = 1 ∧ iter 119 1137012641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126334738 ↔ P 1137012641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 126334738 = iter 118 1137012641 := by
  decide +kernel
/-- Cell 6 at j = 3427: u = 99 + 3427*128 = 438755, B = 252722962, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 252722962 = 1 ∧ iter 104 2274506657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252722962 ↔ P 2274506657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 507161. -/
theorem cell6_meet : iter 47 252722962 = iter 47 2274506657 := by
  decide +kernel
/-- Cell 7 at j = 3427: u = 35 + 3427*256 = 877347, B = 505351954, arrivals 121/129. -/
theorem cell7_arrivals :
    iter 121 505351954 = 1 ∧ iter 129 4548167585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505351954 ↔ P 4548167585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 505351954 = iter 128 4548167585 := by
  decide +kernel
/-- Cell 8 at j = 3427: u = 419 + 3427*512 = 1755043, B = 1010904850, arrivals 106/138. -/
theorem cell8_arrivals :
    iter 106 1010904850 = 1 ∧ iter 138 9098143649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010904850 ↔ P 9098143649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1010904850 = iter 137 9098143649 := by
  decide +kernel
/-- Cell 9 at j = 3427: u = 675 + 3427*1024 = 3509923, B = 2021715730, arrivals 96/139. -/
theorem cell9_arrivals :
    iter 96 2021715730 = 1 ∧ iter 139 18195441569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2021715730 ↔ P 18195441569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2021715730 ≠ iter k 18195441569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3427: u = 163 + 3427*2048 = 7018659, B = 4042747666, arrivals 108/143. -/
theorem cell10_arrivals :
    iter 108 4042747666 = 1 ∧ iter 143 36384728993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4042747666 ↔ P 36384728993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4042747666 ≠ iter k 36384728993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3427: u = 1187 + 3427*4096 = 14038179, B = 8085991186, arrivals 95/133. -/
theorem cell11_arrivals :
    iter 95 8085991186 = 1 ∧ iter 133 72773920673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8085991186 ↔ P 72773920673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 8085991186 = iter 132 72773920673 := by
  decide +kernel
/-- Cell 12 at j = 3427: u = 7331 + 3427*8192 = 28081315, B = 16174837522, arrivals 199/110. -/
theorem cell12_arrivals :
    iter 199 16174837522 = 1 ∧ iter 110 145573537697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16174837522 ↔ P 145573537697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16174837522 ≠ iter k 145573537697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3427: u = 3235 + 3427*16384 = 56151203, B = 32343093010, arrivals 173/135. -/
theorem cell13_arrivals :
    iter 173 32343093010 = 1 ∧ iter 135 291087837089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32343093010 ↔ P 291087837089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 32343093010 = iter 172 291087837089 := by
  decide +kernel
/-- Cell 14 at j = 3427: u = 11427 + 3427*32768 = 112307363, B = 64689041170, arrivals 228/166. -/
theorem cell14_arrivals :
    iter 228 64689041170 = 1 ∧ iter 166 582201370529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64689041170 ↔ P 582201370529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 64689041170 = iter 227 582201370529 := by
  decide +kernel
/-- Cell 16 at j = 3427: u = 27811 + 3427*131072 = 449211555, B = 258745855762, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 258745855762 = 1 ∧ iter 184 2328712701857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258745855762 ↔ P 2328712701857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 768386702. -/
theorem cell16_meet : iter 29 258745855762 = iter 29 2328712701857 := by
  decide +kernel
/-- Cell 17 at j = 3427: u = 224419 + 3427*262144 = 898591907, B = 517588938514, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 517588938514 = 1 ∧ iter 169 4658300446625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517588938514 ↔ P 4658300446625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 334262. -/
theorem cell17_meet : iter 122 517588938514 = iter 122 4658300446625 := by
  decide +kernel
/-- Cell 18 at j = 3427: u = 93347 + 3427*524288 = 1796828323, B = 1034973114130, arrivals 102/186. -/
theorem cell18_arrivals :
    iter 102 1034973114130 = 1 ∧ iter 186 9314758027169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034973114130 ↔ P 9314758027169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1034973114130 = iter 185 9314758027169 := by
  decide +kernel
/-- Cell 28 at j = 3427: u = 409824419 + 3427*452984832 = 1552788843683, B = 894406373961490, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 894406373961490 = 1 ∧ iter 210 8049657365653409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894406373961490 ↔ P 8049657365653409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 37393314761. -/
theorem cell28_meet : iter 51 894406373961490 = iter 51 8049657365653409 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3427: [2, 3, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15795730 ≠ iter k 142161569 ∧
    iter k 31589650 ≠ iter k 284306849 ∧
    iter k 2021715730 ≠ iter k 18195441569 ∧
    iter k 4042747666 ≠ iter k 36384728993 ∧
    iter k 16174837522 ≠ iter k 145573537697 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3427
