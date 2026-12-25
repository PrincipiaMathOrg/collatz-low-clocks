set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1201.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1201, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1201 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1201.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1201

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










/-- Cell 0 at j = 1201: u = 0 + 1201*2 = 2402, B = 1383634, arrivals 106/130. -/
theorem cell0_arrivals :
    iter 106 1383634 = 1 ∧ iter 130 12452705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1383634 ↔ P 12452705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1383634 = iter 129 12452705 := by
  decide +kernel
/-- Cell 1 at j = 1201: u = 1 + 1201*4 = 4805, B = 2767762, arrivals 150/131. -/
theorem cell1_arrivals :
    iter 150 2767762 = 1 ∧ iter 131 24909857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2767762 ↔ P 24909857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2767762 ≠ iter k 24909857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1201: u = 7 + 1201*8 = 9615, B = 5538322, arrivals 151/151. -/
theorem cell2_arrivals :
    iter 151 5538322 = 1 ∧ iter 151 49844897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5538322 ↔ P 49844897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 182. -/
theorem cell2_meet : iter 91 5538322 = iter 91 49844897 := by
  decide +kernel
/-- Cell 3 at j = 1201: u = 11 + 1201*16 = 19227, B = 11074834, arrivals 109/133. -/
theorem cell3_arrivals :
    iter 109 11074834 = 1 ∧ iter 133 99673505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11074834 ↔ P 99673505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 11074834 = iter 132 99673505 := by
  decide +kernel
/-- Cell 4 at j = 1201: u = 19 + 1201*32 = 38451, B = 22147858, arrivals 88/153. -/
theorem cell4_arrivals :
    iter 88 22147858 = 1 ∧ iter 153 199330721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22147858 ↔ P 199330721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22147858 ≠ iter k 199330721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1201: u = 3 + 1201*64 = 76867, B = 44275474, arrivals 97/181. -/
theorem cell5_arrivals :
    iter 97 44275474 = 1 ∧ iter 181 398479265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44275474 ↔ P 398479265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 44275474 = iter 180 398479265 := by
  decide +kernel
/-- Cell 6 at j = 1201: u = 99 + 1201*128 = 153827, B = 88604434, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 88604434 = 1 ∧ iter 112 797439905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88604434 ↔ P 797439905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 8419997. -/
theorem cell6_meet : iter 24 88604434 = iter 24 797439905 := by
  decide +kernel
/-- Cell 7 at j = 1201: u = 35 + 1201*256 = 307491, B = 177114898, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 177114898 = 1 ∧ iter 137 1594034081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177114898 ↔ P 1594034081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 26597234. -/
theorem cell7_meet : iter 17 177114898 = iter 17 1594034081 := by
  decide +kernel
/-- Cell 8 at j = 1201: u = 419 + 1201*512 = 615331, B = 354430738, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 354430738 = 1 ∧ iter 114 3189876641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354430738 ↔ P 3189876641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 29938862. -/
theorem cell8_meet : iter 21 354430738 = iter 21 3189876641 := by
  decide +kernel
/-- Cell 9 at j = 1201: u = 675 + 1201*1024 = 1230499, B = 708767506, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 708767506 = 1 ∧ iter 139 6378907553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708767506 ↔ P 6378907553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 29934893. -/
theorem cell9_meet : iter 22 708767506 = iter 22 6378907553 := by
  decide +kernel
/-- Cell 10 at j = 1201: u = 163 + 1201*2048 = 2459811, B = 1416851218, arrivals 178/189. -/
theorem cell10_arrivals :
    iter 178 1416851218 = 1 ∧ iter 189 12751660961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1416851218 ↔ P 12751660961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1416851218 ≠ iter k 12751660961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1201: u = 1187 + 1201*4096 = 4920483, B = 2834198290, arrivals 187/95. -/
theorem cell11_arrivals :
    iter 187 2834198290 = 1 ∧ iter 95 25507784609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2834198290 ↔ P 25507784609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 2834198290 = iter 186 25507784609 := by
  decide +kernel
/-- Cell 12 at j = 1201: u = 7331 + 1201*8192 = 9845923, B = 5671251730, arrivals 118/188. -/
theorem cell12_arrivals :
    iter 118 5671251730 = 1 ∧ iter 188 51041265569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5671251730 ↔ P 51041265569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5671251730 = iter 187 51041265569 := by
  decide +kernel
/-- Cell 13 at j = 1201: u = 3235 + 1201*16384 = 19680419, B = 11335921426, arrivals 143/154. -/
theorem cell13_arrivals :
    iter 143 11335921426 = 1 ∧ iter 154 102023292833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11335921426 ↔ P 102023292833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11335921426 ≠ iter k 102023292833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1201: u = 11427 + 1201*32768 = 39365795, B = 22674698002, arrivals 182/209. -/
theorem cell14_arrivals :
    iter 182 22674698002 = 1 ∧ iter 209 204072282017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22674698002 ↔ P 204072282017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22674698002 ≠ iter k 204072282017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1201: u = 27811 + 1201*131072 = 157445283, B = 90688483090, arrivals 157/222. -/
theorem cell16_arrivals :
    iter 157 90688483090 = 1 ∧ iter 222 816196347809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90688483090 ↔ P 816196347809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 90688483090 ≠ iter k 816196347809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1201: u = 224419 + 1201*262144 = 315059363, B = 181474193170, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 181474193170 = 1 ∧ iter 193 1633267738529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181474193170 ↔ P 1633267738529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 102, value 25697. -/
theorem cell17_meet : iter 102 181474193170 = iter 102 1633267738529 := by
  decide +kernel
/-- Cell 18 at j = 1201: u = 93347 + 1201*524288 = 629763235, B = 362743623442, arrivals 156/194. -/
theorem cell18_arrivals :
    iter 156 362743623442 = 1 ∧ iter 194 3264692610977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362743623442 ↔ P 3264692610977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 362743623442 = iter 193 3264692610977 := by
  decide +kernel
/-- Cell 28 at j = 1201: u = 409824419 + 1201*452984832 = 544444607651, B = 313600094007058, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 313600094007058 = 1 ∧ iter 180 2822400846063521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313600094007058 ↔ P 2822400846063521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 2074198529. -/
theorem cell28_meet : iter 60 313600094007058 = iter 60 2822400846063521 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1201: [1, 4, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2767762 ≠ iter k 24909857 ∧
    iter k 22147858 ≠ iter k 199330721 ∧
    iter k 1416851218 ≠ iter k 12751660961 ∧
    iter k 11335921426 ≠ iter k 102023292833 ∧
    iter k 22674698002 ≠ iter k 204072282017 ∧
    iter k 90688483090 ≠ iter k 816196347809 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1201
