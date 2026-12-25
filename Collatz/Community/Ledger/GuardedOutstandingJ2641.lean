set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2641.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2641, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2641 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2641.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2641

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










/-- Cell 0 at j = 2641: u = 0 + 2641*2 = 5282, B = 3042514, arrivals 112/93. -/
theorem cell0_arrivals :
    iter 112 3042514 = 1 ∧ iter 93 27382625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3042514 ↔ P 27382625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3042514 ≠ iter k 27382625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2641: u = 1 + 2641*4 = 10565, B = 6085522, arrivals 75/91. -/
theorem cell1_arrivals :
    iter 75 6085522 = 1 ∧ iter 91 54769697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6085522 ↔ P 54769697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 6085522 = iter 90 54769697 := by
  decide +kernel
/-- Cell 2 at j = 2641: u = 7 + 2641*8 = 21135, B = 12173842, arrivals 149/176. -/
theorem cell2_arrivals :
    iter 149 12173842 = 1 ∧ iter 176 109564577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12173842 ↔ P 109564577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12173842 ≠ iter k 109564577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2641: u = 11 + 2641*16 = 42267, B = 24345874, arrivals 93/177. -/
theorem cell3_arrivals :
    iter 93 24345874 = 1 ∧ iter 177 219112865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24345874 ↔ P 219112865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 24345874 = iter 176 219112865 := by
  decide +kernel
/-- Cell 4 at j = 2641: u = 19 + 2641*32 = 84531, B = 48689938, arrivals 146/178. -/
theorem cell4_arrivals :
    iter 146 48689938 = 1 ∧ iter 178 438209441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48689938 ↔ P 438209441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 48689938 = iter 177 438209441 := by
  decide +kernel
/-- Cell 5 at j = 2641: u = 3 + 2641*64 = 169027, B = 97359634, arrivals 179/190. -/
theorem cell5_arrivals :
    iter 179 97359634 = 1 ∧ iter 190 876236705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97359634 ↔ P 876236705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97359634 ≠ iter k 876236705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2641: u = 99 + 2641*128 = 338147, B = 194772754, arrivals 153/118. -/
theorem cell6_arrivals :
    iter 153 194772754 = 1 ∧ iter 118 1752954785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194772754 ↔ P 1752954785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194772754 ≠ iter k 1752954785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2641: u = 35 + 2641*256 = 676131, B = 389451538, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 389451538 = 1 ∧ iter 119 3505063841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389451538 ↔ P 3505063841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 58483694. -/
theorem cell7_meet : iter 17 389451538 = iter 17 3505063841 := by
  decide +kernel
/-- Cell 8 at j = 2641: u = 419 + 2641*512 = 1352611, B = 779104018, arrivals 182/120. -/
theorem cell8_arrivals :
    iter 182 779104018 = 1 ∧ iter 120 7011936161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779104018 ↔ P 7011936161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 779104018 = iter 181 7011936161 := by
  decide +kernel
/-- Cell 9 at j = 2641: u = 675 + 2641*1024 = 2705059, B = 1558114066, arrivals 156/67. -/
theorem cell9_arrivals :
    iter 156 1558114066 = 1 ∧ iter 67 14023026593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1558114066 ↔ P 14023026593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1558114066 ≠ iter k 14023026593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2641: u = 163 + 2641*2048 = 5408931, B = 3115544338, arrivals 184/138. -/
theorem cell10_arrivals :
    iter 184 3115544338 = 1 ∧ iter 138 28039899041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3115544338 ↔ P 28039899041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3115544338 = iter 183 28039899041 := by
  decide +kernel
/-- Cell 11 at j = 2641: u = 1187 + 2641*4096 = 10818723, B = 6231584530, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6231584530 = 1 ∧ iter 185 56084260769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6231584530 ↔ P 56084260769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 1343. -/
theorem cell11_meet : iter 122 6231584530 = iter 122 56084260769 := by
  decide +kernel
/-- Cell 12 at j = 2641: u = 7331 + 2641*8192 = 21642403, B = 12466024210, arrivals 235/124. -/
theorem cell12_arrivals :
    iter 235 12466024210 = 1 ∧ iter 124 112194217889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12466024210 ↔ P 112194217889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12466024210 ≠ iter k 112194217889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2641: u = 3235 + 2641*16384 = 43273379, B = 24925466386, arrivals 198/198. -/
theorem cell13_arrivals :
    iter 198 24925466386 = 1 ∧ iter 198 224329197473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24925466386 ↔ P 224329197473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 556409. -/
theorem cell13_meet : iter 63 24925466386 = iter 63 224329197473 := by
  decide +kernel
/-- Cell 14 at j = 2641: u = 11427 + 2641*32768 = 86551715, B = 49853787922, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 49853787922 = 1 ∧ iter 188 448684091297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49853787922 ↔ P 448684091297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 86, value 1903601. -/
theorem cell14_meet : iter 86 49853787922 = iter 86 448684091297 := by
  decide +kernel
/-- Cell 16 at j = 2641: u = 27811 + 2641*131072 = 346188963, B = 199404842770, arrivals 201/128. -/
theorem cell16_arrivals :
    iter 201 199404842770 = 1 ∧ iter 128 1794643584929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199404842770 ↔ P 1794643584929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 199404842770 ≠ iter k 1794643584929 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2641: u = 224419 + 2641*262144 = 692546723, B = 398906912530, arrivals 129/191. -/
theorem cell17_arrivals :
    iter 129 398906912530 = 1 ∧ iter 191 3590162212769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398906912530 ↔ P 3590162212769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 398906912530 = iter 190 3590162212769 := by
  decide +kernel
/-- Cell 18 at j = 2641: u = 93347 + 2641*524288 = 1384737955, B = 797609062162, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 797609062162 = 1 ∧ iter 130 7178481559457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797609062162 ↔ P 7178481559457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 29641259. -/
theorem cell18_meet : iter 48 797609062162 = iter 48 7178481559457 := by
  decide +kernel
/-- Cell 28 at j = 2641: u = 409824419 + 2641*452984832 = 1196742765731, B = 689323833061138, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 689323833061138 = 1 ∧ iter 197 6203914497550241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689323833061138 ↔ P 6203914497550241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 68312249039. -/
theorem cell28_meet : iter 45 689323833061138 = iter 45 6203914497550241 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2641: [0, 2, 5, 6, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3042514 ≠ iter k 27382625 ∧
    iter k 12173842 ≠ iter k 109564577 ∧
    iter k 97359634 ≠ iter k 876236705 ∧
    iter k 194772754 ≠ iter k 1752954785 ∧
    iter k 1558114066 ≠ iter k 14023026593 ∧
    iter k 12466024210 ≠ iter k 112194217889 ∧
    iter k 199404842770 ≠ iter k 1794643584929 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2641
