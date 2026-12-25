set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 861.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 861, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 861 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 861.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ861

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










/-- Cell 0 at j = 861: u = 0 + 861*2 = 1722, B = 991954, arrivals 96/166. -/
theorem cell0_arrivals :
    iter 96 991954 = 1 ∧ iter 166 8927585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991954 ↔ P 8927585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 991954 = iter 165 8927585 := by
  decide +kernel
/-- Cell 1 at j = 861: u = 1 + 861*4 = 3445, B = 1984402, arrivals 83/113. -/
theorem cell1_arrivals :
    iter 83 1984402 = 1 ∧ iter 113 17859617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1984402 ↔ P 17859617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1984402 = iter 112 17859617 := by
  decide +kernel
/-- Cell 2 at j = 861: u = 7 + 861*8 = 6895, B = 3971602, arrivals 130/84. -/
theorem cell2_arrivals :
    iter 130 3971602 = 1 ∧ iter 84 35744417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3971602 ↔ P 35744417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 3971602 = iter 129 35744417 := by
  decide +kernel
/-- Cell 3 at j = 861: u = 11 + 861*16 = 13787, B = 7941394, arrivals 85/85. -/
theorem cell3_arrivals :
    iter 85 7941394 = 1 ∧ iter 85 71472545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7941394 ↔ P 71472545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 38. -/
theorem cell3_meet : iter 70 7941394 = iter 70 71472545 := by
  decide +kernel
/-- Cell 4 at j = 861: u = 19 + 861*32 = 27571, B = 15880978, arrivals 170/189. -/
theorem cell4_arrivals :
    iter 170 15880978 = 1 ∧ iter 189 142928801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15880978 ↔ P 142928801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15880978 ≠ iter k 142928801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 861: u = 3 + 861*64 = 55107, B = 31741714, arrivals 87/117. -/
theorem cell5_arrivals :
    iter 87 31741714 = 1 ∧ iter 117 285675425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31741714 ↔ P 285675425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 31741714 = iter 116 285675425 := by
  decide +kernel
/-- Cell 6 at j = 861: u = 99 + 861*128 = 110307, B = 63536914, arrivals 88/88. -/
theorem cell6_arrivals :
    iter 88 63536914 = 1 ∧ iter 88 571832225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63536914 ↔ P 571832225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 38. -/
theorem cell6_meet : iter 73 63536914 = iter 73 571832225 := by
  decide +kernel
/-- Cell 7 at j = 861: u = 35 + 861*256 = 220451, B = 126979858, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 126979858 = 1 ∧ iter 146 1142818721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126979858 ↔ P 1142818721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 1508348. -/
theorem cell7_meet : iter 27 126979858 = iter 27 1142818721 := by
  decide +kernel
/-- Cell 8 at j = 861: u = 419 + 861*512 = 441251, B = 254160658, arrivals 90/166. -/
theorem cell8_arrivals :
    iter 90 254160658 = 1 ∧ iter 166 2287445921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254160658 ↔ P 2287445921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 254160658 = iter 165 2287445921 := by
  decide +kernel
/-- Cell 9 at j = 861: u = 675 + 861*1024 = 882339, B = 508227346, arrivals 121/175. -/
theorem cell9_arrivals :
    iter 121 508227346 = 1 ∧ iter 175 4574046113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508227346 ↔ P 4574046113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 508227346 = iter 174 4574046113 := by
  decide +kernel
/-- Cell 10 at j = 861: u = 163 + 861*2048 = 1763491, B = 1015770898, arrivals 195/176. -/
theorem cell10_arrivals :
    iter 195 1015770898 = 1 ∧ iter 176 9141938081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015770898 ↔ P 9141938081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1015770898 ≠ iter k 9141938081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 861: u = 1187 + 861*4096 = 3527843, B = 2032037650, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 2032037650 = 1 ∧ iter 139 18288338849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2032037650 ↔ P 18288338849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 10874288. -/
theorem cell11_meet : iter 44 2032037650 = iter 44 18288338849 := by
  decide +kernel
/-- Cell 12 at j = 861: u = 7331 + 861*8192 = 7060643, B = 4066930450, arrivals 197/132. -/
theorem cell12_arrivals :
    iter 197 4066930450 = 1 ∧ iter 132 36602374049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4066930450 ↔ P 36602374049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4066930450 ≠ iter k 36602374049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 861: u = 3235 + 861*16384 = 14109859, B = 8127278866, arrivals 152/144. -/
theorem cell13_arrivals :
    iter 152 8127278866 = 1 ∧ iter 144 73145509793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8127278866 ↔ P 73145509793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 8127278866 = iter 151 73145509793 := by
  decide +kernel
/-- Cell 14 at j = 861: u = 11427 + 861*32768 = 28224675, B = 16257412882, arrivals 123/180. -/
theorem cell14_arrivals :
    iter 123 16257412882 = 1 ∧ iter 180 146316715937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16257412882 ↔ P 146316715937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16257412882 ≠ iter k 146316715937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 861: u = 27811 + 861*131072 = 112880803, B = 65019342610, arrivals 182/209. -/
theorem cell16_arrivals :
    iter 182 65019342610 = 1 ∧ iter 209 585174083489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65019342610 ↔ P 585174083489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 65019342610 ≠ iter k 585174083489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 861: u = 224419 + 861*262144 = 225930403, B = 130135912210, arrivals 99/221. -/
theorem cell17_arrivals :
    iter 99 130135912210 = 1 ∧ iter 221 1171223209889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130135912210 ↔ P 1171223209889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 130135912210 = iter 220 1171223209889 := by
  decide +kernel
/-- Cell 18 at j = 861: u = 93347 + 861*524288 = 451505315, B = 260067061522, arrivals 127/260. -/
theorem cell18_arrivals :
    iter 127 260067061522 = 1 ∧ iter 260 2340603553697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260067061522 ↔ P 2340603553697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 260067061522 ≠ iter k 2340603553697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 861: u = 409824419 + 861*452984832 = 390429764771, B = 224887544508178, arrivals 292/208. -/
theorem cell28_arrivals :
    iter 292 224887544508178 = 1 ∧ iter 208 2023987900573601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224887544508178 ↔ P 2023987900573601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 224887544508178 = iter 291 2023987900573601 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 861: [4, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15880978 ≠ iter k 142928801 ∧
    iter k 1015770898 ≠ iter k 9141938081 ∧
    iter k 4066930450 ≠ iter k 36602374049 ∧
    iter k 16257412882 ≠ iter k 146316715937 ∧
    iter k 65019342610 ≠ iter k 585174083489 ∧
    iter k 260067061522 ≠ iter k 2340603553697 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ861
