set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3739.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3739, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3739 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3739.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3739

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










/-- Cell 0 at j = 3739: u = 0 + 3739*2 = 7478, B = 4307410, arrivals 138/111. -/
theorem cell0_arrivals :
    iter 138 4307410 = 1 ∧ iter 111 38766689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4307410 ↔ P 38766689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4307410 ≠ iter k 38766689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3739: u = 1 + 3739*4 = 14957, B = 8615314, arrivals 139/112. -/
theorem cell1_arrivals :
    iter 139 8615314 = 1 ∧ iter 112 77537825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8615314 ↔ P 77537825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8615314 ≠ iter k 77537825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3739: u = 7 + 3739*8 = 29919, B = 17233426, arrivals 83/102. -/
theorem cell2_arrivals :
    iter 83 17233426 = 1 ∧ iter 102 155100833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17233426 ↔ P 155100833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17233426 ≠ iter k 155100833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3739: u = 11 + 3739*16 = 59835, B = 34465042, arrivals 76/114. -/
theorem cell3_arrivals :
    iter 76 34465042 = 1 ∧ iter 114 310185377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34465042 ↔ P 310185377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 34465042 = iter 113 310185377 := by
  decide +kernel
/-- Cell 4 at j = 3739: u = 19 + 3739*32 = 119667, B = 68928274, arrivals 104/226. -/
theorem cell4_arrivals :
    iter 104 68928274 = 1 ∧ iter 226 620354465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68928274 ↔ P 620354465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 225, value 2. -/
theorem cell4_meet : iter 225 68928274 = iter 225 620354465 := by
  decide +kernel
/-- Cell 5 at j = 3739: u = 3 + 3739*64 = 239299, B = 137836306, arrivals 162/124. -/
theorem cell5_arrivals :
    iter 162 137836306 = 1 ∧ iter 124 1240526753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137836306 ↔ P 1240526753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 137836306 = iter 161 1240526753 := by
  decide +kernel
/-- Cell 6 at j = 3739: u = 99 + 3739*128 = 478691, B = 275726098, arrivals 139/79. -/
theorem cell6_arrivals :
    iter 139 275726098 = 1 ∧ iter 79 2481534881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275726098 ↔ P 2481534881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 275726098 = iter 138 2481534881 := by
  decide +kernel
/-- Cell 7 at j = 3739: u = 35 + 3739*256 = 957219, B = 551358226, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 551358226 = 1 ∧ iter 140 4962224033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551358226 ↔ P 4962224033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 2121999626. -/
theorem cell7_meet : iter 25 551358226 = iter 25 4962224033 := by
  decide +kernel
/-- Cell 8 at j = 3739: u = 419 + 3739*512 = 1914787, B = 1102917394, arrivals 81/211. -/
theorem cell8_arrivals :
    iter 81 1102917394 = 1 ∧ iter 211 9926256545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102917394 ↔ P 9926256545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 1102917394 = iter 210 9926256545 := by
  decide +kernel
/-- Cell 9 at j = 3739: u = 675 + 3739*1024 = 3829411, B = 2205740818, arrivals 120/147. -/
theorem cell9_arrivals :
    iter 120 2205740818 = 1 ∧ iter 147 19851667361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2205740818 ↔ P 19851667361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2205740818 ≠ iter k 19851667361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3739: u = 163 + 3739*2048 = 7657635, B = 4410797842, arrivals 148/232. -/
theorem cell10_arrivals :
    iter 148 4410797842 = 1 ∧ iter 232 39697180577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4410797842 ↔ P 39697180577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4410797842 = iter 231 39697180577 := by
  decide +kernel
/-- Cell 11 at j = 3739: u = 1187 + 3739*4096 = 15316131, B = 8822091538, arrivals 168/122. -/
theorem cell11_arrivals :
    iter 168 8822091538 = 1 ∧ iter 122 79398823841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8822091538 ↔ P 79398823841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8822091538 = iter 167 79398823841 := by
  decide +kernel
/-- Cell 12 at j = 3739: u = 7331 + 3739*8192 = 30637219, B = 17647038226, arrivals 123/215. -/
theorem cell12_arrivals :
    iter 123 17647038226 = 1 ∧ iter 215 158823344033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17647038226 ↔ P 158823344033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 17647038226 = iter 214 158823344033 := by
  decide +kernel
/-- Cell 13 at j = 3739: u = 3235 + 3739*16384 = 61263011, B = 35287494418, arrivals 146/170. -/
theorem cell13_arrivals :
    iter 146 35287494418 = 1 ∧ iter 170 317587449761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35287494418 ↔ P 317587449761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 35287494418 = iter 169 317587449761 := by
  decide +kernel
/-- Cell 14 at j = 3739: u = 11427 + 3739*32768 = 122530979, B = 70577843986, arrivals 125/236. -/
theorem cell14_arrivals :
    iter 125 70577843986 = 1 ∧ iter 236 635200595873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70577843986 ↔ P 635200595873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70577843986 ≠ iter k 635200595873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3739: u = 27811 + 3739*131072 = 490106019, B = 282301067026, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 282301067026 = 1 ∧ iter 154 2540709603233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282301067026 ↔ P 2540709603233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 558891749. -/
theorem cell16_meet : iter 28 282301067026 = iter 28 2540709603233 := by
  decide +kernel
/-- Cell 17 at j = 3739: u = 224419 + 3739*262144 = 980380835, B = 564699361042, arrivals 155/285. -/
theorem cell17_arrivals :
    iter 155 564699361042 = 1 ∧ iter 285 5082294249377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564699361042 ↔ P 5082294249377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 284, value 2. -/
theorem cell17_meet : iter 284 564699361042 = iter 284 5082294249377 := by
  decide +kernel
/-- Cell 18 at j = 3739: u = 93347 + 3739*524288 = 1960406179, B = 1129193959186, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 1129193959186 = 1 ∧ iter 151 10162745632673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129193959186 ↔ P 10162745632673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 4726262. -/
theorem cell18_meet : iter 67 1129193959186 = iter 67 10162745632673 := by
  decide +kernel
/-- Cell 28 at j = 3739: u = 409824419 + 3739*452984832 = 1694120111267, B = 975813184089874, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 975813184089874 = 1 ∧ iter 226 8782318656808865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975813184089874 ↔ P 8782318656808865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 257875868297. -/
theorem cell28_meet : iter 42 975813184089874 = iter 42 8782318656808865 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3739: [0, 1, 2, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4307410 ≠ iter k 38766689 ∧
    iter k 8615314 ≠ iter k 77537825 ∧
    iter k 17233426 ≠ iter k 155100833 ∧
    iter k 2205740818 ≠ iter k 19851667361 ∧
    iter k 70577843986 ≠ iter k 635200595873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3739
