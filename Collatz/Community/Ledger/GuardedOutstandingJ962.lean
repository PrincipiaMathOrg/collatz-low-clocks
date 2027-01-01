set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 962.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 962, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 962 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 962.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ962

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










/-- Cell 0 at j = 962: u = 0 + 962*2 = 1924, B = 1108306, arrivals 117/174. -/
theorem cell0_arrivals :
    iter 117 1108306 = 1 ∧ iter 174 9974753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108306 ↔ P 9974753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1108306 ≠ iter k 9974753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 962: u = 1 + 962*4 = 3849, B = 2217106, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 2217106 = 1 ∧ iter 118 19953953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2217106 ↔ P 19953953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 110981. -/
theorem cell1_meet : iter 17 2217106 = iter 17 19953953 := by
  decide +kernel
/-- Cell 2 at j = 962: u = 7 + 962*8 = 7703, B = 4437010, arrivals 119/111. -/
theorem cell2_arrivals :
    iter 119 4437010 = 1 ∧ iter 111 39933089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4437010 ↔ P 39933089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 4437010 = iter 118 39933089 := by
  decide +kernel
/-- Cell 3 at j = 962: u = 11 + 962*16 = 15403, B = 8872210, arrivals 139/112. -/
theorem cell3_arrivals :
    iter 139 8872210 = 1 ∧ iter 112 79849889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8872210 ↔ P 79849889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8872210 ≠ iter k 79849889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 962: u = 19 + 962*32 = 30803, B = 17742610, arrivals 140/97. -/
theorem cell4_arrivals :
    iter 140 17742610 = 1 ∧ iter 97 159683489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17742610 ↔ P 159683489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17742610 ≠ iter k 159683489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 962: u = 3 + 962*64 = 61571, B = 35464978, arrivals 149/98. -/
theorem cell5_arrivals :
    iter 149 35464978 = 1 ∧ iter 98 319184801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35464978 ↔ P 319184801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35464978 ≠ iter k 319184801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 962: u = 99 + 962*128 = 123235, B = 70983442, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 70983442 = 1 ∧ iter 161 638850977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70983442 ↔ P 638850977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 1709381. -/
theorem cell6_meet : iter 45 70983442 = iter 45 638850977 := by
  decide +kernel
/-- Cell 7 at j = 962: u = 35 + 962*256 = 246307, B = 141872914, arrivals 162/78. -/
theorem cell7_arrivals :
    iter 162 141872914 = 1 ∧ iter 78 1276856225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141872914 ↔ P 1276856225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 141872914 = iter 161 1276856225 := by
  decide +kernel
/-- Cell 8 at j = 962: u = 419 + 962*512 = 492963, B = 283946770, arrivals 144/190. -/
theorem cell8_arrivals :
    iter 144 283946770 = 1 ∧ iter 190 2555520929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283946770 ↔ P 2555520929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 283946770 = iter 189 2555520929 := by
  decide +kernel
/-- Cell 9 at j = 962: u = 675 + 962*1024 = 985763, B = 567799570, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 567799570 = 1 ∧ iter 153 5110196129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567799570 ↔ P 5110196129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 30351071. -/
theorem cell9_meet : iter 28 567799570 = iter 28 5110196129 := by
  decide +kernel
/-- Cell 10 at j = 962: u = 163 + 962*2048 = 1970339, B = 1134915346, arrivals 165/103. -/
theorem cell10_arrivals :
    iter 165 1134915346 = 1 ∧ iter 103 10214238113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134915346 ↔ P 10214238113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 1134915346 = iter 164 10214238113 := by
  decide +kernel
/-- Cell 11 at j = 962: u = 1187 + 962*4096 = 3941539, B = 2270326546, arrivals 104/204. -/
theorem cell11_arrivals :
    iter 104 2270326546 = 1 ∧ iter 204 20432938913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2270326546 ↔ P 20432938913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 2270326546 = iter 203 20432938913 := by
  decide +kernel
/-- Cell 12 at j = 962: u = 7331 + 962*8192 = 7888035, B = 4543508242, arrivals 194/121. -/
theorem cell12_arrivals :
    iter 194 4543508242 = 1 ∧ iter 121 40891574177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4543508242 ↔ P 40891574177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4543508242 ≠ iter k 40891574177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 962: u = 3235 + 962*16384 = 15764643, B = 9080434450, arrivals 149/279. -/
theorem cell13_arrivals :
    iter 149 9080434450 = 1 ∧ iter 279 81723910049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9080434450 ↔ P 81723910049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 278, value 2. -/
theorem cell13_meet : iter 278 9080434450 = iter 278 81723910049 := by
  decide +kernel
/-- Cell 14 at j = 962: u = 11427 + 962*32768 = 31534243, B = 18163724050, arrivals 215/107. -/
theorem cell14_arrivals :
    iter 215 18163724050 = 1 ∧ iter 107 163473516449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18163724050 ↔ P 163473516449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 18163724050 = iter 214 163473516449 := by
  decide +kernel
/-- Cell 16 at j = 962: u = 27811 + 962*131072 = 126119075, B = 72644587282, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 72644587282 = 1 ∧ iter 133 653801285537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72644587282 ↔ P 653801285537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 854192. -/
theorem cell16_meet : iter 56 72644587282 = iter 56 653801285537 := by
  decide +kernel
/-- Cell 17 at j = 962: u = 224419 + 962*262144 = 252406947, B = 145386401554, arrivals 218/210. -/
theorem cell17_arrivals :
    iter 218 145386401554 = 1 ∧ iter 210 1308477613985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145386401554 ↔ P 1308477613985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 145386401554 = iter 217 1308477613985 := by
  decide +kernel
/-- Cell 18 at j = 962: u = 93347 + 962*524288 = 504458403, B = 290568040210, arrivals 184/200. -/
theorem cell18_arrivals :
    iter 184 290568040210 = 1 ∧ iter 200 2615112361889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290568040210 ↔ P 2615112361889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 290568040210 = iter 199 2615112361889 := by
  decide +kernel
/-- Cell 28 at j = 962: u = 409824419 + 962*452984832 = 436181232803, B = 251240390094610, arrivals 186/289. -/
theorem cell28_arrivals :
    iter 186 251240390094610 = 1 ∧ iter 289 2261163510851489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251240390094610 ↔ P 2261163510851489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 251240390094610 ≠ iter k 2261163510851489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 962: [0, 3, 4, 5, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1108306 ≠ iter k 9974753 ∧
    iter k 8872210 ≠ iter k 79849889 ∧
    iter k 17742610 ≠ iter k 159683489 ∧
    iter k 35464978 ≠ iter k 319184801 ∧
    iter k 4543508242 ≠ iter k 40891574177 ∧
    iter k 251240390094610 ≠ iter k 2261163510851489 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ962
