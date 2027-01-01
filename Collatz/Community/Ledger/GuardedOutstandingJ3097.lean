set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3097.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3097, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3097 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3097.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3097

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










/-- Cell 0 at j = 3097: u = 0 + 3097*2 = 6194, B = 3567826, arrivals 68/114. -/
theorem cell0_arrivals :
    iter 68 3567826 = 1 ∧ iter 114 32110433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3567826 ↔ P 32110433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3567826 = iter 113 32110433 := by
  decide +kernel
/-- Cell 1 at j = 3097: u = 1 + 3097*4 = 12389, B = 7136146, arrivals 69/145. -/
theorem cell1_arrivals :
    iter 69 7136146 = 1 ∧ iter 145 64225313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7136146 ↔ P 64225313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7136146 = iter 144 64225313 := by
  decide +kernel
/-- Cell 2 at j = 3097: u = 7 + 3097*8 = 24783, B = 14275090, arrivals 70/116. -/
theorem cell2_arrivals :
    iter 70 14275090 = 1 ∧ iter 116 128475809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14275090 ↔ P 128475809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14275090 = iter 115 128475809 := by
  decide +kernel
/-- Cell 3 at j = 3097: u = 11 + 3097*16 = 49563, B = 28548370, arrivals 201/128. -/
theorem cell3_arrivals :
    iter 201 28548370 = 1 ∧ iter 128 256935329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28548370 ↔ P 256935329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28548370 ≠ iter k 256935329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3097: u = 19 + 3097*32 = 99123, B = 57094930, arrivals 148/118. -/
theorem cell4_arrivals :
    iter 148 57094930 = 1 ∧ iter 118 513854369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57094930 ↔ P 513854369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 57094930 = iter 147 513854369 := by
  decide +kernel
/-- Cell 5 at j = 3097: u = 3 + 3097*64 = 198211, B = 114169618, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 114169618 = 1 ∧ iter 111 1027526561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114169618 ↔ P 1027526561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 25805. -/
theorem cell5_meet : iter 66 114169618 = iter 66 1027526561 := by
  decide +kernel
/-- Cell 6 at j = 3097: u = 99 + 3097*128 = 396515, B = 228392722, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 228392722 = 1 ∧ iter 139 2055534497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228392722 ↔ P 2055534497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 8138981. -/
theorem cell6_meet : iter 27 228392722 = iter 27 2055534497 := by
  decide +kernel
/-- Cell 7 at j = 3097: u = 35 + 3097*256 = 792867, B = 456691474, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 456691474 = 1 ∧ iter 178 4110223265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456691474 ↔ P 4110223265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 68581073. -/
theorem cell7_meet : iter 17 456691474 = iter 17 4110223265 := by
  decide +kernel
/-- Cell 8 at j = 3097: u = 419 + 3097*512 = 1586083, B = 913583890, arrivals 106/160. -/
theorem cell8_arrivals :
    iter 106 913583890 = 1 ∧ iter 160 8222255009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913583890 ↔ P 8222255009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 913583890 = iter 159 8222255009 := by
  decide +kernel
/-- Cell 9 at j = 3097: u = 675 + 3097*1024 = 3172003, B = 1827073810, arrivals 142/172. -/
theorem cell9_arrivals :
    iter 142 1827073810 = 1 ∧ iter 172 16443664289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1827073810 ↔ P 16443664289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1827073810 = iter 171 16443664289 := by
  decide +kernel
/-- Cell 10 at j = 3097: u = 163 + 3097*2048 = 6342819, B = 3653463826, arrivals 200/200. -/
theorem cell10_arrivals :
    iter 200 3653463826 = 1 ∧ iter 200 32881174433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3653463826 ↔ P 32881174433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 34877. -/
theorem cell10_meet : iter 88 3653463826 = iter 88 32881174433 := by
  decide +kernel
/-- Cell 11 at j = 3097: u = 1187 + 3097*4096 = 12686499, B = 7307423506, arrivals 163/125. -/
theorem cell11_arrivals :
    iter 163 7307423506 = 1 ∧ iter 125 65766811553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7307423506 ↔ P 65766811553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7307423506 = iter 162 65766811553 := by
  decide +kernel
/-- Cell 12 at j = 3097: u = 7331 + 3097*8192 = 25377955, B = 14617702162, arrivals 80/164. -/
theorem cell12_arrivals :
    iter 80 14617702162 = 1 ∧ iter 164 131559319457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14617702162 ↔ P 131559319457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14617702162 = iter 163 131559319457 := by
  decide +kernel
/-- Cell 13 at j = 3097: u = 3235 + 3097*16384 = 50744483, B = 29228822290, arrivals 95/127. -/
theorem cell13_arrivals :
    iter 95 29228822290 = 1 ∧ iter 127 263059400609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29228822290 ↔ P 263059400609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 29228822290 = iter 126 263059400609 := by
  decide +kernel
/-- Cell 14 at j = 3097: u = 11427 + 3097*32768 = 101493923, B = 58460499730, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 58460499730 = 1 ∧ iter 193 526144497569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58460499730 ↔ P 526144497569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 16497776. -/
theorem cell14_meet : iter 53 58460499730 = iter 53 526144497569 := by
  decide +kernel
/-- Cell 16 at j = 3097: u = 27811 + 3097*131072 = 405957795, B = 233831690002, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 233831690002 = 1 ∧ iter 114 2104485210017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233831690002 ↔ P 2104485210017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 27464069. -/
theorem cell16_meet : iter 40 233831690002 = iter 40 2104485210017 := by
  decide +kernel
/-- Cell 17 at j = 3097: u = 224419 + 3097*262144 = 812084387, B = 467760606994, arrivals 207/150. -/
theorem cell17_arrivals :
    iter 207 467760606994 = 1 ∧ iter 150 4209845462945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467760606994 ↔ P 4209845462945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 467760606994 ≠ iter k 4209845462945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3097: u = 93347 + 3097*524288 = 1623813283, B = 935316451090, arrivals 189/319. -/
theorem cell18_arrivals :
    iter 189 935316451090 = 1 ∧ iter 319 8417848059809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935316451090 ↔ P 8417848059809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 318, value 2. -/
theorem cell18_meet : iter 318 935316451090 = iter 318 8417848059809 := by
  decide +kernel
/-- Cell 28 at j = 3097: u = 409824419 + 3097*452984832 = 1403303849123, B = 808303017094930, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 808303017094930 = 1 ∧ iter 205 7274727153854369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808303017094930 ↔ P 7274727153854369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 168776966459. -/
theorem cell28_meet : iter 36 808303017094930 = iter 36 7274727153854369 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3097: [3, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28548370 ≠ iter k 256935329 ∧
    iter k 467760606994 ≠ iter k 4209845462945 :=
  ⟨cell3_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3097
