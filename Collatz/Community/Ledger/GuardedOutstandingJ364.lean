set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 364.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 364, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 364 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 364.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ364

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










/-- Cell 0 at j = 364: u = 0 + 364*2 = 728, B = 419410, arrivals 114/152. -/
theorem cell0_arrivals :
    iter 114 419410 = 1 ∧ iter 152 3774689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419410 ↔ P 3774689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 419410 = iter 151 3774689 := by
  decide +kernel
/-- Cell 1 at j = 364: u = 1 + 364*4 = 1457, B = 839314, arrivals 104/161. -/
theorem cell1_arrivals :
    iter 104 839314 = 1 ∧ iter 161 7553825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839314 ↔ P 7553825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 839314 ≠ iter k 7553825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 364: u = 7 + 364*8 = 2919, B = 1681426, arrivals 89/97. -/
theorem cell2_arrivals :
    iter 89 1681426 = 1 ∧ iter 97 15132833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1681426 ↔ P 15132833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 1681426 = iter 96 15132833 := by
  decide +kernel
/-- Cell 3 at j = 364: u = 11 + 364*16 = 5835, B = 3361042, arrivals 79/136. -/
theorem cell3_arrivals :
    iter 79 3361042 = 1 ∧ iter 136 30249377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3361042 ↔ P 30249377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3361042 ≠ iter k 30249377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 364: u = 19 + 364*32 = 11667, B = 6720274, arrivals 118/61. -/
theorem cell4_arrivals :
    iter 118 6720274 = 1 ∧ iter 61 60482465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6720274 ↔ P 60482465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6720274 ≠ iter k 60482465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 364: u = 3 + 364*64 = 23299, B = 13420306, arrivals 146/81. -/
theorem cell5_arrivals :
    iter 146 13420306 = 1 ∧ iter 81 120782753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13420306 ↔ P 120782753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13420306 ≠ iter k 120782753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 364: u = 99 + 364*128 = 46691, B = 26894098, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 26894098 = 1 ∧ iter 101 242046881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26894098 ↔ P 242046881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 5111444. -/
theorem cell6_meet : iter 23 26894098 = iter 23 242046881 := by
  decide +kernel
/-- Cell 7 at j = 364: u = 35 + 364*256 = 93219, B = 53694226, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 53694226 = 1 ∧ iter 110 483248033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53694226 ↔ P 483248033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5375486. -/
theorem cell7_meet : iter 16 53694226 = iter 16 483248033 := by
  decide +kernel
/-- Cell 8 at j = 364: u = 419 + 364*512 = 186787, B = 107589394, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 107589394 = 1 ∧ iter 168 968304545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107589394 ↔ P 968304545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 3422. -/
theorem cell8_meet : iter 72 107589394 = iter 72 968304545 := by
  decide +kernel
/-- Cell 9 at j = 364: u = 675 + 364*1024 = 373411, B = 215084818, arrivals 188/169. -/
theorem cell9_arrivals :
    iter 188 215084818 = 1 ∧ iter 169 1935763361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215084818 ↔ P 1935763361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 215084818 ≠ iter k 1935763361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 364: u = 163 + 364*2048 = 745635, B = 429485842, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 429485842 = 1 ∧ iter 113 3865372577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429485842 ↔ P 3865372577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 1199. -/
theorem cell10_meet : iter 66 429485842 = iter 66 3865372577 := by
  decide +kernel
/-- Cell 11 at j = 364: u = 1187 + 364*4096 = 1492131, B = 859467538, arrivals 171/144. -/
theorem cell11_arrivals :
    iter 171 859467538 = 1 ∧ iter 144 7735207841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859467538 ↔ P 7735207841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 859467538 ≠ iter k 7735207841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 364: u = 7331 + 364*8192 = 2989219, B = 1721790226, arrivals 172/191. -/
theorem cell12_arrivals :
    iter 172 1721790226 = 1 ∧ iter 191 15496112033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1721790226 ↔ P 15496112033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1721790226 ≠ iter k 15496112033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 364: u = 3235 + 364*16384 = 5967011, B = 3436998418, arrivals 230/230. -/
theorem cell13_arrivals :
    iter 230 3436998418 = 1 ∧ iter 230 30932985761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3436998418 ↔ P 30932985761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 3495707. -/
theorem cell13_meet : iter 67 3436998418 = iter 67 30932985761 := by
  decide +kernel
/-- Cell 14 at j = 364: u = 11427 + 364*32768 = 11938979, B = 6876851986, arrivals 109/147. -/
theorem cell14_arrivals :
    iter 109 6876851986 = 1 ∧ iter 147 61891667873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6876851986 ↔ P 61891667873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 6876851986 = iter 146 61891667873 := by
  decide +kernel
/-- Cell 16 at j = 364: u = 27811 + 364*131072 = 47738019, B = 27497099026, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 27497099026 = 1 ∧ iter 119 247473891233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27497099026 ↔ P 247473891233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 232531013. -/
theorem cell16_meet : iter 37 27497099026 = iter 37 247473891233 := by
  decide +kernel
/-- Cell 17 at j = 364: u = 224419 + 364*262144 = 95644835, B = 55091425042, arrivals 112/158. -/
theorem cell17_arrivals :
    iter 112 55091425042 = 1 ∧ iter 158 495822825377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55091425042 ↔ P 495822825377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 55091425042 = iter 157 495822825377 := by
  decide +kernel
/-- Cell 18 at j = 364: u = 93347 + 364*524288 = 190934179, B = 109978087186, arrivals 178/235. -/
theorem cell18_arrivals :
    iter 178 109978087186 = 1 ∧ iter 235 989802784673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109978087186 ↔ P 989802784673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 109978087186 ≠ iter k 989802784673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 364: u = 409824419 + 364*452984832 = 165296303267, B = 95210670681874, arrivals 178/240. -/
theorem cell28_arrivals :
    iter 178 95210670681874 = 1 ∧ iter 240 856896036136865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95210670681874 ↔ P 856896036136865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 95210670681874 = iter 239 856896036136865 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 364: [1, 3, 4, 5, 9, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 839314 ≠ iter k 7553825 ∧
    iter k 3361042 ≠ iter k 30249377 ∧
    iter k 6720274 ≠ iter k 60482465 ∧
    iter k 13420306 ≠ iter k 120782753 ∧
    iter k 215084818 ≠ iter k 1935763361 ∧
    iter k 859467538 ≠ iter k 7735207841 ∧
    iter k 1721790226 ≠ iter k 15496112033 ∧
    iter k 109978087186 ≠ iter k 989802784673 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ364
