set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2284.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2284, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2284 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2284.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2284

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










/-- Cell 0 at j = 2284: u = 0 + 2284*2 = 4568, B = 2631250, arrivals 104/188. -/
theorem cell0_arrivals :
    iter 104 2631250 = 1 ∧ iter 188 23681249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2631250 ↔ P 23681249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 2631250 = iter 187 23681249 := by
  decide +kernel
/-- Cell 1 at j = 2284: u = 1 + 2284*4 = 9137, B = 5262994, arrivals 86/162. -/
theorem cell1_arrivals :
    iter 86 5262994 = 1 ∧ iter 162 47366945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5262994 ↔ P 47366945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5262994 = iter 161 47366945 := by
  decide +kernel
/-- Cell 2 at j = 2284: u = 7 + 2284*8 = 18279, B = 10528786, arrivals 60/217. -/
theorem cell2_arrivals :
    iter 60 10528786 = 1 ∧ iter 217 94759073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10528786 ↔ P 94759073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10528786 ≠ iter k 94759073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2284: u = 11 + 2284*16 = 36555, B = 21055762, arrivals 118/156. -/
theorem cell3_arrivals :
    iter 118 21055762 = 1 ∧ iter 156 189501857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21055762 ↔ P 189501857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 21055762 = iter 155 189501857 := by
  decide +kernel
/-- Cell 4 at j = 2284: u = 19 + 2284*32 = 73107, B = 42109714, arrivals 89/119. -/
theorem cell4_arrivals :
    iter 89 42109714 = 1 ∧ iter 119 378987425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42109714 ↔ P 378987425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 42109714 = iter 118 378987425 := by
  decide +kernel
/-- Cell 5 at j = 2284: u = 3 + 2284*64 = 146179, B = 84199186, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 84199186 = 1 ∧ iter 90 757792673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84199186 ↔ P 757792673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 15842. -/
theorem cell5_meet : iter 52 84199186 = iter 52 757792673 := by
  decide +kernel
/-- Cell 6 at j = 2284: u = 99 + 2284*128 = 292451, B = 168451858, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 168451858 = 1 ∧ iter 91 1516066721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168451858 ↔ P 1516066721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 21343763. -/
theorem cell6_meet : iter 22 168451858 = iter 22 1516066721 := by
  decide +kernel
/-- Cell 7 at j = 2284: u = 35 + 2284*256 = 584739, B = 336809746, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 336809746 = 1 ∧ iter 111 3031287713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336809746 ↔ P 3031287713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33719006. -/
theorem cell7_meet : iter 16 336809746 = iter 16 3031287713 := by
  decide +kernel
/-- Cell 8 at j = 2284: u = 419 + 2284*512 = 1169827, B = 673820434, arrivals 223/93. -/
theorem cell8_arrivals :
    iter 223 673820434 = 1 ∧ iter 93 6064383905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673820434 ↔ P 6064383905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 222, value 2. -/
theorem cell8_meet : iter 222 673820434 = iter 222 6064383905 := by
  decide +kernel
/-- Cell 9 at j = 2284: u = 675 + 2284*1024 = 2339491, B = 1347546898, arrivals 124/162. -/
theorem cell9_arrivals :
    iter 124 1347546898 = 1 ∧ iter 162 12127922081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1347546898 ↔ P 12127922081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1347546898 = iter 161 12127922081 := by
  decide +kernel
/-- Cell 10 at j = 2284: u = 163 + 2284*2048 = 4677795, B = 2694410002, arrivals 114/198. -/
theorem cell10_arrivals :
    iter 114 2694410002 = 1 ∧ iter 198 24249690017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2694410002 ↔ P 24249690017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2694410002 = iter 197 24249690017 := by
  decide +kernel
/-- Cell 11 at j = 2284: u = 1187 + 2284*4096 = 9356451, B = 5389315858, arrivals 172/199. -/
theorem cell11_arrivals :
    iter 172 5389315858 = 1 ∧ iter 199 48503842721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5389315858 ↔ P 48503842721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5389315858 ≠ iter k 48503842721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2284: u = 7331 + 2284*8192 = 18717859, B = 10781486866, arrivals 265/227. -/
theorem cell12_arrivals :
    iter 265 10781486866 = 1 ∧ iter 227 97033381793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10781486866 ↔ P 97033381793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 264, value 2. -/
theorem cell12_meet : iter 264 10781486866 = iter 264 97033381793 := by
  decide +kernel
/-- Cell 13 at j = 2284: u = 3235 + 2284*16384 = 37424291, B = 21556391698, arrivals 117/147. -/
theorem cell13_arrivals :
    iter 117 21556391698 = 1 ∧ iter 147 194007525281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21556391698 ↔ P 194007525281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 146, value 2. -/
theorem cell13_meet : iter 146 21556391698 = iter 146 194007525281 := by
  decide +kernel
/-- Cell 14 at j = 2284: u = 11427 + 2284*32768 = 74853539, B = 43115638546, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 43115638546 = 1 ∧ iter 118 388040746913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43115638546 ↔ P 388040746913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 9613748. -/
theorem cell14_meet : iter 47 43115638546 = iter 47 388040746913 := by
  decide +kernel
/-- Cell 16 at j = 2284: u = 27811 + 2284*131072 = 299396259, B = 172452245266, arrivals 199/199. -/
theorem cell16_arrivals :
    iter 199 172452245266 = 1 ∧ iter 199 1552070207393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172452245266 ↔ P 1552070207393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 80, value 46825580. -/
theorem cell16_meet : iter 80 172452245266 = iter 80 1552070207393 := by
  decide +kernel
/-- Cell 17 at j = 2284: u = 224419 + 2284*262144 = 598961315, B = 345001717522, arrivals 102/170. -/
theorem cell17_arrivals :
    iter 102 345001717522 = 1 ∧ iter 170 3105015457697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345001717522 ↔ P 3105015457697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 345001717522 = iter 169 3105015457697 := by
  decide +kernel
/-- Cell 18 at j = 2284: u = 93347 + 2284*524288 = 1197567139, B = 689798672146, arrivals 152/290. -/
theorem cell18_arrivals :
    iter 152 689798672146 = 1 ∧ iter 290 6208188049313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689798672146 ↔ P 6208188049313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 289, value 2. -/
theorem cell18_meet : iter 289 689798672146 = iter 289 6208188049313 := by
  decide +kernel
/-- Cell 28 at j = 2284: u = 409824419 + 2284*452984832 = 1035027180707, B = 596175656087314, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 596175656087314 = 1 ∧ iter 176 5365580904785825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596175656087314 ↔ P 5365580904785825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 59081229947. -/
theorem cell28_meet : iter 45 596175656087314 = iter 45 5365580904785825 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2284: [2, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10528786 ≠ iter k 94759073 ∧
    iter k 5389315858 ≠ iter k 48503842721 :=
  ⟨cell2_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2284
