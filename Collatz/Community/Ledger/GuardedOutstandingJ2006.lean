set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2006.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2006, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2006 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2006.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2006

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










/-- Cell 0 at j = 2006: u = 0 + 2006*2 = 4012, B = 2310994, arrivals 107/88. -/
theorem cell0_arrivals :
    iter 107 2310994 = 1 ∧ iter 88 20798945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2310994 ↔ P 20798945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2310994 ≠ iter k 20798945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2006: u = 1 + 2006*4 = 8025, B = 4622482, arrivals 108/100. -/
theorem cell1_arrivals :
    iter 108 4622482 = 1 ∧ iter 100 41602337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4622482 ↔ P 41602337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 4622482 = iter 107 41602337 := by
  decide +kernel
/-- Cell 2 at j = 2006: u = 7 + 2006*8 = 16055, B = 9247762, arrivals 128/139. -/
theorem cell2_arrivals :
    iter 128 9247762 = 1 ∧ iter 139 83229857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9247762 ↔ P 83229857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9247762 ≠ iter k 83229857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2006: u = 11 + 2006*16 = 32107, B = 18493714, arrivals 129/110. -/
theorem cell3_arrivals :
    iter 129 18493714 = 1 ∧ iter 110 166443425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18493714 ↔ P 166443425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18493714 ≠ iter k 166443425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2006: u = 19 + 2006*32 = 64211, B = 36985618, arrivals 76/73. -/
theorem cell4_arrivals :
    iter 76 36985618 = 1 ∧ iter 73 332870561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36985618 ↔ P 332870561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36985618 ≠ iter k 332870561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2006: u = 3 + 2006*64 = 128387, B = 73950994, arrivals 77/77. -/
theorem cell5_arrivals :
    iter 77 73950994 = 1 ∧ iter 77 665558945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73950994 ↔ P 665558945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 247061. -/
theorem cell5_meet : iter 32 73950994 = iter 32 665558945 := by
  decide +kernel
/-- Cell 6 at j = 2006: u = 99 + 2006*128 = 256867, B = 147955474, arrivals 216/216. -/
theorem cell6_arrivals :
    iter 216 147955474 = 1 ∧ iter 216 1331599265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147955474 ↔ P 1331599265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 686414. -/
theorem cell6_meet : iter 87 147955474 = iter 87 1331599265 := by
  decide +kernel
/-- Cell 7 at j = 2006: u = 35 + 2006*256 = 513571, B = 295816978, arrivals 152/95. -/
theorem cell7_arrivals :
    iter 152 295816978 = 1 ∧ iter 95 2662352801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295816978 ↔ P 2662352801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 295816978 ≠ iter k 2662352801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2006: u = 419 + 2006*512 = 1027491, B = 591834898, arrivals 245/218. -/
theorem cell8_arrivals :
    iter 245 591834898 = 1 ∧ iter 218 5326514081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591834898 ↔ P 5326514081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 591834898 ≠ iter k 5326514081 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2006: u = 675 + 2006*1024 = 2054819, B = 1183575826, arrivals 257/97. -/
theorem cell9_arrivals :
    iter 257 1183575826 = 1 ∧ iter 97 10652182433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183575826 ↔ P 10652182433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 256, value 2. -/
theorem cell9_meet : iter 256 1183575826 = iter 256 10652182433 := by
  decide +kernel
/-- Cell 10 at j = 2006: u = 163 + 2006*2048 = 4108451, B = 2366467858, arrivals 117/117. -/
theorem cell10_arrivals :
    iter 117 2366467858 = 1 ∧ iter 117 21298210721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2366467858 ↔ P 21298210721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 8930. -/
theorem cell10_meet : iter 83 2366467858 = iter 83 21298210721 := by
  decide +kernel
/-- Cell 11 at j = 2006: u = 1187 + 2006*4096 = 8217763, B = 4733431570, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4733431570 = 1 ∧ iter 132 42600884129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4733431570 ↔ P 42600884129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 15813758. -/
theorem cell11_meet : iter 32 4733431570 = iter 32 42600884129 := by
  decide +kernel
/-- Cell 12 at j = 2006: u = 7331 + 2006*8192 = 16440483, B = 9469718290, arrivals 133/203. -/
theorem cell12_arrivals :
    iter 133 9469718290 = 1 ∧ iter 203 85227464609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9469718290 ↔ P 85227464609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 9469718290 = iter 202 85227464609 := by
  decide +kernel
/-- Cell 13 at j = 2006: u = 3235 + 2006*16384 = 32869539, B = 18932854546, arrivals 150/242. -/
theorem cell13_arrivals :
    iter 150 18932854546 = 1 ∧ iter 242 170395690913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18932854546 ↔ P 170395690913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 241, value 2. -/
theorem cell13_meet : iter 241 18932854546 = iter 241 170395690913 := by
  decide +kernel
/-- Cell 14 at j = 2006: u = 11427 + 2006*32768 = 65744035, B = 37868564242, arrivals 121/151. -/
theorem cell14_arrivals :
    iter 121 37868564242 = 1 ∧ iter 151 340817078177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37868564242 ↔ P 340817078177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 37868564242 = iter 150 340817078177 := by
  decide +kernel
/-- Cell 16 at j = 2006: u = 27811 + 2006*131072 = 262958243, B = 151463948050, arrivals 142/153. -/
theorem cell16_arrivals :
    iter 142 151463948050 = 1 ∧ iter 153 1363175532449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151463948050 ↔ P 1363175532449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 151463948050 ≠ iter k 1363175532449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2006: u = 224419 + 2006*262144 = 526085283, B = 303025123090, arrivals 124/265. -/
theorem cell17_arrivals :
    iter 124 303025123090 = 1 ∧ iter 265 2727226107809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303025123090 ↔ P 2727226107809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 303025123090 ≠ iter k 2727226107809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2006: u = 93347 + 2006*524288 = 1051815075, B = 605845483282, arrivals 144/163. -/
theorem cell18_arrivals :
    iter 144 605845483282 = 1 ∧ iter 163 5452609349537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605845483282 ↔ P 5452609349537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 605845483282 ≠ iter k 5452609349537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2006: u = 409824419 + 2006*452984832 = 909097397411, B = 523640100908818, arrivals 233/244. -/
theorem cell28_arrivals :
    iter 233 523640100908818 = 1 ∧ iter 244 4712760908179361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523640100908818 ↔ P 4712760908179361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 523640100908818 ≠ iter k 4712760908179361 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2006: [0, 2, 3, 4, 7, 8, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2310994 ≠ iter k 20798945 ∧
    iter k 9247762 ≠ iter k 83229857 ∧
    iter k 18493714 ≠ iter k 166443425 ∧
    iter k 36985618 ≠ iter k 332870561 ∧
    iter k 295816978 ≠ iter k 2662352801 ∧
    iter k 591834898 ≠ iter k 5326514081 ∧
    iter k 151463948050 ≠ iter k 1363175532449 ∧
    iter k 303025123090 ≠ iter k 2727226107809 ∧
    iter k 605845483282 ≠ iter k 5452609349537 ∧
    iter k 523640100908818 ≠ iter k 4712760908179361 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2006
