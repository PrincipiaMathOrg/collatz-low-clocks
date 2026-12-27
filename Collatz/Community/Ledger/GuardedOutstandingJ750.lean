set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 750.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 750, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 750 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 750.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ750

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










/-- Cell 0 at j = 750: u = 0 + 750*2 = 1500, B = 864082, arrivals 142/180. -/
theorem cell0_arrivals :
    iter 142 864082 = 1 ∧ iter 180 7776737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864082 ↔ P 7776737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 864082 = iter 179 7776737 := by
  decide +kernel
/-- Cell 1 at j = 750: u = 1 + 750*4 = 3001, B = 1728658, arrivals 124/97. -/
theorem cell1_arrivals :
    iter 124 1728658 = 1 ∧ iter 97 15557921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1728658 ↔ P 15557921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1728658 ≠ iter k 15557921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 750: u = 7 + 750*8 = 6007, B = 3460114, arrivals 79/120. -/
theorem cell2_arrivals :
    iter 79 3460114 = 1 ∧ iter 120 31141025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3460114 ↔ P 31141025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3460114 ≠ iter k 31141025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 750: u = 11 + 750*16 = 12011, B = 6918418, arrivals 118/164. -/
theorem cell3_arrivals :
    iter 118 6918418 = 1 ∧ iter 164 62265761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6918418 ↔ P 62265761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 6918418 = iter 163 62265761 := by
  decide +kernel
/-- Cell 4 at j = 750: u = 19 + 750*32 = 24019, B = 13835026, arrivals 146/127. -/
theorem cell4_arrivals :
    iter 146 13835026 = 1 ∧ iter 127 124515233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13835026 ↔ P 124515233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13835026 ≠ iter k 124515233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 750: u = 3 + 750*64 = 48003, B = 27649810, arrivals 74/166. -/
theorem cell5_arrivals :
    iter 74 27649810 = 1 ∧ iter 166 248848289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27649810 ↔ P 248848289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 27649810 = iter 165 248848289 := by
  decide +kernel
/-- Cell 6 at j = 750: u = 99 + 750*128 = 96099, B = 55353106, arrivals 140/175. -/
theorem cell6_arrivals :
    iter 140 55353106 = 1 ∧ iter 175 498177953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55353106 ↔ P 498177953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 55353106 ≠ iter k 498177953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 750: u = 35 + 750*256 = 192035, B = 110612242, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 110612242 = 1 ∧ iter 168 995510177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110612242 ↔ P 995510177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 103934. -/
theorem cell7_meet : iter 37 110612242 = iter 37 995510177 := by
  decide +kernel
/-- Cell 8 at j = 750: u = 419 + 750*512 = 384419, B = 221425426, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 221425426 = 1 ∧ iter 150 1992828833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221425426 ↔ P 1992828833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 24938489. -/
theorem cell8_meet : iter 19 221425426 = iter 19 1992828833 := by
  decide +kernel
/-- Cell 9 at j = 750: u = 675 + 750*1024 = 768675, B = 442756882, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 442756882 = 1 ∧ iter 151 3984811937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442756882 ↔ P 3984811937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 1184690. -/
theorem cell9_meet : iter 45 442756882 = iter 45 3984811937 := by
  decide +kernel
/-- Cell 10 at j = 750: u = 163 + 750*2048 = 1536163, B = 884829970, arrivals 79/190. -/
theorem cell10_arrivals :
    iter 79 884829970 = 1 ∧ iter 190 7963469729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884829970 ↔ P 7963469729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 884829970 ≠ iter k 7963469729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 750: u = 1187 + 750*4096 = 3073187, B = 1770155794, arrivals 191/180. -/
theorem cell11_arrivals :
    iter 191 1770155794 = 1 ∧ iter 180 15931402145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1770155794 ↔ P 15931402145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1770155794 ≠ iter k 15931402145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 750: u = 7331 + 750*8192 = 6151331, B = 3543166738, arrivals 130/173. -/
theorem cell12_arrivals :
    iter 130 3543166738 = 1 ∧ iter 173 31888500641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3543166738 ↔ P 31888500641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3543166738 ≠ iter k 31888500641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 750: u = 3235 + 750*16384 = 12291235, B = 7079751442, arrivals 247/247. -/
theorem cell13_arrivals :
    iter 247 7079751442 = 1 ∧ iter 247 63717762977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7079751442 ↔ P 63717762977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 269416712. -/
theorem cell13_meet : iter 38 7079751442 = iter 38 63717762977 := by
  decide +kernel
/-- Cell 14 at j = 750: u = 11427 + 750*32768 = 24587427, B = 14162358034, arrivals 137/167. -/
theorem cell14_arrivals :
    iter 137 14162358034 = 1 ∧ iter 167 127461222305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14162358034 ↔ P 127461222305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 14162358034 = iter 166 127461222305 := by
  decide +kernel
/-- Cell 16 at j = 750: u = 27811 + 750*131072 = 98331811, B = 56639123218, arrivals 177/150. -/
theorem cell16_arrivals :
    iter 177 56639123218 = 1 ∧ iter 150 509752108961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56639123218 ↔ P 509752108961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 56639123218 ≠ iter k 509752108961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 750: u = 224419 + 750*262144 = 196832419, B = 113375473426, arrivals 178/205. -/
theorem cell17_arrivals :
    iter 178 113375473426 = 1 ∧ iter 205 1020379260833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113375473426 ↔ P 1020379260833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 113375473426 ≠ iter k 1020379260833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 750: u = 93347 + 750*524288 = 393309347, B = 226546183954, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 226546183954 = 1 ∧ iter 114 2038915655585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226546183954 ↔ P 2038915655585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 35961860. -/
theorem cell18_meet : iter 57 226546183954 = iter 57 2038915655585 := by
  decide +kernel
/-- Cell 28 at j = 750: u = 409824419 + 750*452984832 = 340148448419, B = 195925506289426, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 195925506289426 = 1 ∧ iter 230 1763329556604833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195925506289426 ↔ P 1763329556604833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 77665163087. -/
theorem cell28_meet : iter 43 195925506289426 = iter 43 1763329556604833 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 750: [1, 2, 4, 6, 10, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1728658 ≠ iter k 15557921 ∧
    iter k 3460114 ≠ iter k 31141025 ∧
    iter k 13835026 ≠ iter k 124515233 ∧
    iter k 55353106 ≠ iter k 498177953 ∧
    iter k 884829970 ≠ iter k 7963469729 ∧
    iter k 1770155794 ≠ iter k 15931402145 ∧
    iter k 3543166738 ≠ iter k 31888500641 ∧
    iter k 56639123218 ≠ iter k 509752108961 ∧
    iter k 113375473426 ≠ iter k 1020379260833 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ750
