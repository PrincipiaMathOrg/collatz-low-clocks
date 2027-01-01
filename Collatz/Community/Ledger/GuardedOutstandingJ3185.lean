set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3185.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3185, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3185 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3185.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3185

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










/-- Cell 0 at j = 3185: u = 0 + 3185*2 = 6370, B = 3669202, arrivals 163/114. -/
theorem cell0_arrivals :
    iter 163 3669202 = 1 ∧ iter 114 33022817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3669202 ↔ P 33022817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3669202 ≠ iter k 33022817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3185: u = 1 + 3185*4 = 12741, B = 7338898, arrivals 134/199. -/
theorem cell1_arrivals :
    iter 134 7338898 = 1 ∧ iter 199 66050081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7338898 ↔ P 66050081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7338898 ≠ iter k 66050081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3185: u = 7 + 3185*8 = 25487, B = 14680594, arrivals 108/127. -/
theorem cell2_arrivals :
    iter 108 14680594 = 1 ∧ iter 127 132125345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14680594 ↔ P 132125345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14680594 ≠ iter k 132125345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3185: u = 11 + 3185*16 = 50971, B = 29359378, arrivals 136/174. -/
theorem cell3_arrivals :
    iter 136 29359378 = 1 ∧ iter 174 264234401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29359378 ↔ P 264234401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 29359378 = iter 173 264234401 := by
  decide +kernel
/-- Cell 4 at j = 3185: u = 19 + 3185*32 = 101939, B = 58716946, arrivals 118/137. -/
theorem cell4_arrivals :
    iter 118 58716946 = 1 ∧ iter 137 528452513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58716946 ↔ P 528452513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58716946 ≠ iter k 528452513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3185: u = 3 + 3185*64 = 203843, B = 117413650, arrivals 260/195. -/
theorem cell5_arrivals :
    iter 260 117413650 = 1 ∧ iter 195 1056722849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117413650 ↔ P 1056722849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117413650 ≠ iter k 1056722849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3185: u = 99 + 3185*128 = 407779, B = 234880786, arrivals 101/139. -/
theorem cell6_arrivals :
    iter 101 234880786 = 1 ∧ iter 139 2113927073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234880786 ↔ P 2113927073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 234880786 = iter 138 2113927073 := by
  decide +kernel
/-- Cell 7 at j = 3185: u = 35 + 3185*256 = 815395, B = 469667602, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 469667602 = 1 ∧ iter 140 4227008417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469667602 ↔ P 4227008417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 70529690. -/
theorem cell7_meet : iter 17 469667602 = iter 17 4227008417 := by
  decide +kernel
/-- Cell 8 at j = 3185: u = 419 + 3185*512 = 1631139, B = 939536146, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 939536146 = 1 ∧ iter 103 8455825313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939536146 ↔ P 8455825313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 79362875. -/
theorem cell8_meet : iter 21 939536146 = iter 21 8455825313 := by
  decide +kernel
/-- Cell 9 at j = 3185: u = 675 + 3185*1024 = 3262115, B = 1878978322, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1878978322 = 1 ∧ iter 180 16910804897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1878978322 ↔ P 16910804897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 79358906. -/
theorem cell9_meet : iter 22 1878978322 = iter 22 16910804897 := by
  decide +kernel
/-- Cell 10 at j = 3185: u = 163 + 3185*2048 = 6523043, B = 3757272850, arrivals 124/124. -/
theorem cell10_arrivals :
    iter 124 3757272850 = 1 ∧ iter 124 33815455649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3757272850 ↔ P 33815455649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 96, value 1262. -/
theorem cell10_meet : iter 96 3757272850 = iter 96 33815455649 := by
  decide +kernel
/-- Cell 11 at j = 3185: u = 1187 + 3185*4096 = 13046947, B = 7515041554, arrivals 106/125. -/
theorem cell11_arrivals :
    iter 106 7515041554 = 1 ∧ iter 125 67635373985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7515041554 ↔ P 67635373985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7515041554 ≠ iter k 67635373985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3185: u = 7331 + 3185*8192 = 26098851, B = 15032938258, arrivals 118/202. -/
theorem cell12_arrivals :
    iter 118 15032938258 = 1 ∧ iter 202 135296444321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15032938258 ↔ P 135296444321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 15032938258 = iter 201 135296444321 := by
  decide +kernel
/-- Cell 13 at j = 3185: u = 3235 + 3185*16384 = 52186275, B = 30059294482, arrivals 184/203. -/
theorem cell13_arrivals :
    iter 184 30059294482 = 1 ∧ iter 203 270533650337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30059294482 ↔ P 270533650337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30059294482 ≠ iter k 270533650337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3185: u = 11427 + 3185*32768 = 104377507, B = 60121444114, arrivals 269/212. -/
theorem cell14_arrivals :
    iter 269 60121444114 = 1 ∧ iter 212 541092997025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60121444114 ↔ P 541092997025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60121444114 ≠ iter k 541092997025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3185: u = 27811 + 3185*131072 = 417492131, B = 240475467538, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 240475467538 = 1 ∧ iter 187 2164279207841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240475467538 ↔ P 2164279207841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 107, value 9578. -/
theorem cell16_meet : iter 107 240475467538 = iter 107 2164279207841 := by
  decide +kernel
/-- Cell 17 at j = 3185: u = 224419 + 3185*262144 = 835153059, B = 481048162066, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 481048162066 = 1 ∧ iter 131 4329433458593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481048162066 ↔ P 4329433458593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 533. -/
theorem cell17_meet : iter 109 481048162066 = iter 109 4329433458593 := by
  decide +kernel
/-- Cell 18 at j = 3185: u = 93347 + 3185*524288 = 1669950627, B = 961891561234, arrivals 235/208. -/
theorem cell18_arrivals :
    iter 235 961891561234 = 1 ∧ iter 208 8657024051105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961891561234 ↔ P 8657024051105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 961891561234 ≠ iter k 8657024051105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3185: u = 409824419 + 3185*452984832 = 1443166514339, B = 831263912259346, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 831263912259346 = 1 ∧ iter 240 7481375210334113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831263912259346 ↔ P 7481375210334113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 130178471258. -/
theorem cell28_meet : iter 38 831263912259346 = iter 38 7481375210334113 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3185: [0, 1, 2, 4, 5, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3669202 ≠ iter k 33022817 ∧
    iter k 7338898 ≠ iter k 66050081 ∧
    iter k 14680594 ≠ iter k 132125345 ∧
    iter k 58716946 ≠ iter k 528452513 ∧
    iter k 117413650 ≠ iter k 1056722849 ∧
    iter k 7515041554 ≠ iter k 67635373985 ∧
    iter k 30059294482 ≠ iter k 270533650337 ∧
    iter k 60121444114 ≠ iter k 541092997025 ∧
    iter k 961891561234 ≠ iter k 8657024051105 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3185
