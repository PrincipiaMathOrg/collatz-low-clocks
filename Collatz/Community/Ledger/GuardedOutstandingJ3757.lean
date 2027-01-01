set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3757.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3757, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3757 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3757.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3757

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










/-- Cell 0 at j = 3757: u = 0 + 3757*2 = 7514, B = 4328146, arrivals 49/81. -/
theorem cell0_arrivals :
    iter 49 4328146 = 1 ∧ iter 81 38953313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4328146 ↔ P 38953313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 2. -/
theorem cell0_meet : iter 80 4328146 = iter 80 38953313 := by
  decide +kernel
/-- Cell 1 at j = 3757: u = 1 + 3757*4 = 15029, B = 8656786, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8656786 = 1 ∧ iter 120 77911073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8656786 ↔ P 77911073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 61769. -/
theorem cell1_meet : iter 42 8656786 = iter 42 77911073 := by
  decide +kernel
/-- Cell 2 at j = 3757: u = 7 + 3757*8 = 30063, B = 17316370, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 17316370 = 1 ∧ iter 121 155847329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17316370 ↔ P 155847329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17316370 ≠ iter k 155847329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3757: u = 11 + 3757*16 = 60123, B = 34630930, arrivals 136/122. -/
theorem cell3_arrivals :
    iter 136 34630930 = 1 ∧ iter 122 311678369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34630930 ↔ P 311678369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 34630930 = iter 135 311678369 := by
  decide +kernel
/-- Cell 4 at j = 3757: u = 19 + 3757*32 = 120243, B = 69260050, arrivals 104/137. -/
theorem cell4_arrivals :
    iter 104 69260050 = 1 ∧ iter 137 623340449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69260050 ↔ P 623340449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69260050 ≠ iter k 623340449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3757: u = 3 + 3757*64 = 240451, B = 138499858, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 138499858 = 1 ∧ iter 143 1246498721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138499858 ↔ P 1246498721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 370586. -/
theorem cell5_meet : iter 45 138499858 = iter 45 1246498721 := by
  decide +kernel
/-- Cell 6 at j = 3757: u = 99 + 3757*128 = 480995, B = 277053202, arrivals 255/201. -/
theorem cell6_arrivals :
    iter 255 277053202 = 1 ∧ iter 201 2493478817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277053202 ↔ P 2493478817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 254, value 2. -/
theorem cell6_meet : iter 254 277053202 = iter 254 2493478817 := by
  decide +kernel
/-- Cell 7 at j = 3757: u = 35 + 3757*256 = 961827, B = 554012434, arrivals 145/229. -/
theorem cell7_arrivals :
    iter 145 554012434 = 1 ∧ iter 229 4986111905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554012434 ↔ P 4986111905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 228, value 2. -/
theorem cell7_meet : iter 228 554012434 = iter 228 4986111905 := by
  decide +kernel
/-- Cell 8 at j = 3757: u = 419 + 3757*512 = 1924003, B = 1108225810, arrivals 141/230. -/
theorem cell8_arrivals :
    iter 141 1108225810 = 1 ∧ iter 230 9974032289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108225810 ↔ P 9974032289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1108225810 ≠ iter k 9974032289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3757: u = 675 + 3757*1024 = 3847843, B = 2216357650, arrivals 109/128. -/
theorem cell9_arrivals :
    iter 109 2216357650 = 1 ∧ iter 128 19947218849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2216357650 ↔ P 19947218849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2216357650 ≠ iter k 19947218849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3757: u = 163 + 3757*2048 = 7694499, B = 4432031506, arrivals 148/143. -/
theorem cell10_arrivals :
    iter 148 4432031506 = 1 ∧ iter 143 39888283553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4432031506 ↔ P 39888283553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4432031506 ≠ iter k 39888283553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3757: u = 1187 + 3757*4096 = 15389859, B = 8864558866, arrivals 252/252. -/
theorem cell11_arrivals :
    iter 252 8864558866 = 1 ∧ iter 252 79781029793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8864558866 ↔ P 79781029793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 14055698. -/
theorem cell11_meet : iter 41 8864558866 = iter 41 79781029793 := by
  decide +kernel
/-- Cell 12 at j = 3757: u = 7331 + 3757*8192 = 30784675, B = 17731972882, arrivals 145/207. -/
theorem cell12_arrivals :
    iter 145 17731972882 = 1 ∧ iter 207 159587755937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17731972882 ↔ P 159587755937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17731972882 = iter 206 159587755937 := by
  decide +kernel
/-- Cell 13 at j = 3757: u = 3235 + 3757*16384 = 61557923, B = 35457363730, arrivals 132/327. -/
theorem cell13_arrivals :
    iter 132 35457363730 = 1 ∧ iter 327 319116273569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35457363730 ↔ P 319116273569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35457363730 ≠ iter k 319116273569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3757: u = 11427 + 3757*32768 = 123120803, B = 70917582610, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 70917582610 = 1 ∧ iter 163 638258243489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70917582610 ↔ P 638258243489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 2852759. -/
theorem cell14_meet : iter 78 70917582610 = iter 78 638258243489 := by
  decide +kernel
/-- Cell 16 at j = 3757: u = 27811 + 3757*131072 = 492465315, B = 283660021522, arrivals 165/116. -/
theorem cell16_arrivals :
    iter 165 283660021522 = 1 ∧ iter 116 2552940193697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283660021522 ↔ P 2552940193697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 283660021522 ≠ iter k 2552940193697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3757: u = 224419 + 3757*262144 = 985099427, B = 567417270034, arrivals 98/117. -/
theorem cell17_arrivals :
    iter 98 567417270034 = 1 ∧ iter 117 5106755430305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567417270034 ↔ P 5106755430305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 567417270034 ≠ iter k 5106755430305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3757: u = 93347 + 3757*524288 = 1969843363, B = 1134629777170, arrivals 213/151. -/
theorem cell18_arrivals :
    iter 213 1134629777170 = 1 ∧ iter 151 10211667994529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134629777170 ↔ P 10211667994529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1134629777170 = iter 212 10211667994529 := by
  decide +kernel
/-- Cell 28 at j = 3757: u = 409824419 + 3757*452984832 = 1702273838243, B = 980509730828050, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 980509730828050 = 1 ∧ iter 156 8824587577452449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980509730828050 ↔ P 8824587577452449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 3017. -/
theorem cell28_meet : iter 127 980509730828050 = iter 127 8824587577452449 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3757: [2, 4, 8, 9, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17316370 ≠ iter k 155847329 ∧
    iter k 69260050 ≠ iter k 623340449 ∧
    iter k 1108225810 ≠ iter k 9974032289 ∧
    iter k 2216357650 ≠ iter k 19947218849 ∧
    iter k 4432031506 ≠ iter k 39888283553 ∧
    iter k 35457363730 ≠ iter k 319116273569 ∧
    iter k 283660021522 ≠ iter k 2552940193697 ∧
    iter k 567417270034 ≠ iter k 5106755430305 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3757
