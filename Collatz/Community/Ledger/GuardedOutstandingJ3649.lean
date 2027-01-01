set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3649.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3649, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3649 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3649.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3649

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










/-- Cell 0 at j = 3649: u = 0 + 3649*2 = 7298, B = 4203730, arrivals 65/214. -/
theorem cell0_arrivals :
    iter 65 4203730 = 1 ∧ iter 214 37833569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4203730 ↔ P 37833569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4203730 ≠ iter k 37833569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3649: u = 1 + 3649*4 = 14597, B = 8407954, arrivals 74/88. -/
theorem cell1_arrivals :
    iter 74 8407954 = 1 ∧ iter 88 75671585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8407954 ↔ P 75671585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 8407954 = iter 87 75671585 := by
  decide +kernel
/-- Cell 2 at j = 3649: u = 7 + 3649*8 = 29199, B = 16818706, arrivals 75/151. -/
theorem cell2_arrivals :
    iter 75 16818706 = 1 ∧ iter 151 151368353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16818706 ↔ P 151368353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16818706 = iter 150 151368353 := by
  decide +kernel
/-- Cell 3 at j = 3649: u = 11 + 3649*16 = 58395, B = 33635602, arrivals 122/90. -/
theorem cell3_arrivals :
    iter 122 33635602 = 1 ∧ iter 90 302720417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33635602 ↔ P 302720417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 33635602 = iter 121 302720417 := by
  decide +kernel
/-- Cell 4 at j = 3649: u = 19 + 3649*32 = 116787, B = 67269394, arrivals 123/69. -/
theorem cell4_arrivals :
    iter 123 67269394 = 1 ∧ iter 69 605424545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67269394 ↔ P 605424545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 67269394 = iter 122 605424545 := by
  decide +kernel
/-- Cell 5 at j = 3649: u = 3 + 3649*64 = 233539, B = 134518546, arrivals 108/116. -/
theorem cell5_arrivals :
    iter 108 134518546 = 1 ∧ iter 116 1210666913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134518546 ↔ P 1210666913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 134518546 = iter 115 1210666913 := by
  decide +kernel
/-- Cell 6 at j = 3649: u = 99 + 3649*128 = 467171, B = 269090578, arrivals 174/155. -/
theorem cell6_arrivals :
    iter 174 269090578 = 1 ∧ iter 155 2421815201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269090578 ↔ P 2421815201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 269090578 ≠ iter k 2421815201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3649: u = 35 + 3649*256 = 934179, B = 538087186, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 538087186 = 1 ∧ iter 94 4842784673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538087186 ↔ P 4842784673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 80804216. -/
theorem cell7_meet : iter 17 538087186 = iter 17 4842784673 := by
  decide +kernel
/-- Cell 8 at j = 3649: u = 419 + 3649*512 = 1868707, B = 1076375314, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1076375314 = 1 ∧ iter 111 9687377825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076375314 ↔ P 9687377825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 204573863. -/
theorem cell8_meet : iter 23 1076375314 = iter 23 9687377825 := by
  decide +kernel
/-- Cell 9 at j = 3649: u = 675 + 3649*1024 = 3737251, B = 2152656658, arrivals 223/223. -/
theorem cell9_arrivals :
    iter 223 2152656658 = 1 ∧ iter 223 19373909921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2152656658 ↔ P 19373909921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 460271099. -/
theorem cell9_meet : iter 26 2152656658 = iter 26 19373909921 := by
  decide +kernel
/-- Cell 10 at j = 3649: u = 163 + 3649*2048 = 7473315, B = 4304629522, arrivals 97/178. -/
theorem cell10_arrivals :
    iter 97 4304629522 = 1 ∧ iter 178 38741665697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4304629522 ↔ P 38741665697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4304629522 ≠ iter k 38741665697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3649: u = 1187 + 3649*4096 = 14947491, B = 8609754898, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8609754898 = 1 ∧ iter 179 77487794081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8609754898 ↔ P 77487794081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 155. -/
theorem cell11_meet : iter 124 8609754898 = iter 124 77487794081 := by
  decide +kernel
/-- Cell 12 at j = 3649: u = 7331 + 3649*8192 = 29899939, B = 17222364946, arrivals 85/180. -/
theorem cell12_arrivals :
    iter 85 17222364946 = 1 ∧ iter 180 155001284513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17222364946 ↔ P 155001284513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17222364946 ≠ iter k 155001284513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3649: u = 3235 + 3649*16384 = 59788451, B = 34438147858, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 34438147858 = 1 ∧ iter 132 309943330721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34438147858 ↔ P 309943330721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 615701. -/
theorem cell13_meet : iter 76 34438147858 = iter 76 309943330721 := by
  decide +kernel
/-- Cell 14 at j = 3649: u = 11427 + 3649*32768 = 119581859, B = 68879150866, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 68879150866 = 1 ∧ iter 182 619912357793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68879150866 ↔ P 619912357793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 2306360. -/
theorem cell14_meet : iter 64 68879150866 = iter 64 619912357793 := by
  decide +kernel
/-- Cell 16 at j = 3649: u = 27811 + 3649*131072 = 478309539, B = 275506294546, arrivals 187/276. -/
theorem cell16_arrivals :
    iter 187 275506294546 = 1 ∧ iter 276 2479556650913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275506294546 ↔ P 2479556650913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 275506294546 ≠ iter k 2479556650913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3649: u = 224419 + 3649*262144 = 956787875, B = 551109816082, arrivals 185/277. -/
theorem cell17_arrivals :
    iter 185 551109816082 = 1 ∧ iter 277 4959988344737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551109816082 ↔ P 4959988344737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 276, value 2. -/
theorem cell17_meet : iter 276 551109816082 = iter 276 4959988344737 := by
  decide +kernel
/-- Cell 18 at j = 3649: u = 93347 + 3649*524288 = 1913220259, B = 1102014869266, arrivals 278/137. -/
theorem cell18_arrivals :
    iter 278 1102014869266 = 1 ∧ iter 137 9918133823393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102014869266 ↔ P 9918133823393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1102014869266 ≠ iter k 9918133823393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3649: u = 409824419 + 3649*452984832 = 1653351476387, B = 952330450398994, arrivals 283/283. -/
theorem cell28_arrivals :
    iter 283 952330450398994 = 1 ∧ iter 283 8570974053590945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952330450398994 ↔ P 8570974053590945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 424693363241. -/
theorem cell28_meet : iter 46 952330450398994 = iter 46 8570974053590945 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3649: [0, 6, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4203730 ≠ iter k 37833569 ∧
    iter k 269090578 ≠ iter k 2421815201 ∧
    iter k 4304629522 ≠ iter k 38741665697 ∧
    iter k 17222364946 ≠ iter k 155001284513 ∧
    iter k 275506294546 ≠ iter k 2479556650913 ∧
    iter k 1102014869266 ≠ iter k 9918133823393 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3649
