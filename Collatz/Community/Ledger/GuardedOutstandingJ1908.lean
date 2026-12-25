set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1908.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1908, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1908 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1908.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1908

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










/-- Cell 0 at j = 1908: u = 0 + 1908*2 = 3816, B = 2198098, arrivals 83/118. -/
theorem cell0_arrivals :
    iter 83 2198098 = 1 ∧ iter 118 19782881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2198098 ↔ P 19782881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2198098 ≠ iter k 19782881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1908: u = 1 + 1908*4 = 7633, B = 4396690, arrivals 100/119. -/
theorem cell1_arrivals :
    iter 100 4396690 = 1 ∧ iter 119 39570209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4396690 ↔ P 39570209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4396690 ≠ iter k 39570209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1908: u = 7 + 1908*8 = 15271, B = 8796178, arrivals 82/82. -/
theorem cell2_arrivals :
    iter 82 8796178 = 1 ∧ iter 82 79165601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8796178 ↔ P 79165601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 223157. -/
theorem cell2_meet : iter 37 8796178 = iter 37 79165601 := by
  decide +kernel
/-- Cell 3 at j = 1908: u = 11 + 1908*16 = 30539, B = 17590546, arrivals 167/159. -/
theorem cell3_arrivals :
    iter 167 17590546 = 1 ∧ iter 159 158314913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17590546 ↔ P 158314913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 17590546 = iter 166 158314913 := by
  decide +kernel
/-- Cell 4 at j = 1908: u = 19 + 1908*32 = 61075, B = 35179282, arrivals 84/141. -/
theorem cell4_arrivals :
    iter 84 35179282 = 1 ∧ iter 141 316613537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35179282 ↔ P 316613537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35179282 ≠ iter k 316613537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1908: u = 3 + 1908*64 = 122115, B = 70338322, arrivals 88/161. -/
theorem cell5_arrivals :
    iter 88 70338322 = 1 ∧ iter 161 633044897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70338322 ↔ P 633044897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70338322 ≠ iter k 633044897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1908: u = 99 + 1908*128 = 244323, B = 140730130, arrivals 132/162. -/
theorem cell6_arrivals :
    iter 132 140730130 = 1 ∧ iter 162 1266571169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140730130 ↔ P 1266571169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 140730130 = iter 161 1266571169 := by
  decide +kernel
/-- Cell 7 at j = 1908: u = 35 + 1908*256 = 488483, B = 281366290, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 281366290 = 1 ∧ iter 106 2532296609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281366290 ↔ P 2532296609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28168400. -/
theorem cell7_meet : iter 16 281366290 = iter 16 2532296609 := by
  decide +kernel
/-- Cell 8 at j = 1908: u = 419 + 1908*512 = 977315, B = 562933522, arrivals 153/145. -/
theorem cell8_arrivals :
    iter 153 562933522 = 1 ∧ iter 145 5066401697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562933522 ↔ P 5066401697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 562933522 = iter 152 5066401697 := by
  decide +kernel
/-- Cell 9 at j = 1908: u = 675 + 1908*1024 = 1954467, B = 1125773074, arrivals 127/154. -/
theorem cell9_arrivals :
    iter 127 1125773074 = 1 ∧ iter 154 10131957665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125773074 ↔ P 10131957665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1125773074 ≠ iter k 10131957665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1908: u = 163 + 1908*2048 = 3907747, B = 2250862354, arrivals 212/174. -/
theorem cell10_arrivals :
    iter 212 2250862354 = 1 ∧ iter 174 20257761185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2250862354 ↔ P 20257761185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2250862354 = iter 211 20257761185 := by
  decide +kernel
/-- Cell 11 at j = 1908: u = 1187 + 1908*4096 = 7816355, B = 4502220562, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4502220562 = 1 ∧ iter 156 40519985057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4502220562 ↔ P 40519985057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 47537975. -/
theorem cell11_meet : iter 24 4502220562 = iter 24 40519985057 := by
  decide +kernel
/-- Cell 12 at j = 1908: u = 7331 + 1908*8192 = 15637667, B = 9007296274, arrivals 92/157. -/
theorem cell12_arrivals :
    iter 92 9007296274 = 1 ∧ iter 157 81065666465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9007296274 ↔ P 81065666465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9007296274 ≠ iter k 81065666465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1908: u = 3235 + 1908*16384 = 31263907, B = 18008010514, arrivals 158/223. -/
theorem cell13_arrivals :
    iter 158 18008010514 = 1 ∧ iter 223 162072094625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18008010514 ↔ P 162072094625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18008010514 ≠ iter k 162072094625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1908: u = 11427 + 1908*32768 = 62532771, B = 36018876178, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 36018876178 = 1 ∧ iter 151 324169885601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36018876178 ↔ P 324169885601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 10854551. -/
theorem cell14_meet : iter 64 36018876178 = iter 64 324169885601 := by
  decide +kernel
/-- Cell 16 at j = 1908: u = 27811 + 1908*131072 = 250113187, B = 144065195794, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 144065195794 = 1 ∧ iter 180 1296586762145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144065195794 ↔ P 1296586762145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 1218296720. -/
theorem cell16_meet : iter 37 144065195794 = iter 37 1296586762145 := by
  decide +kernel
/-- Cell 17 at j = 1908: u = 224419 + 1908*262144 = 500395171, B = 288227618578, arrivals 162/200. -/
theorem cell17_arrivals :
    iter 162 288227618578 = 1 ∧ iter 200 2594048567201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288227618578 ↔ P 2594048567201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 288227618578 = iter 199 2594048567201 := by
  decide +kernel
/-- Cell 18 at j = 1908: u = 93347 + 1908*524288 = 1000434851, B = 576250474258, arrivals 117/228. -/
theorem cell18_arrivals :
    iter 117 576250474258 = 1 ∧ iter 228 5186254268321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576250474258 ↔ P 5186254268321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 576250474258 ≠ iter k 5186254268321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1908: u = 409824419 + 1908*452984832 = 864704883875, B = 498070013112082, arrivals 168/393. -/
theorem cell28_arrivals :
    iter 168 498070013112082 = 1 ∧ iter 393 4482630118008737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498070013112082 ↔ P 4482630118008737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 498070013112082 ≠ iter k 4482630118008737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1908: [0, 1, 4, 5, 9, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2198098 ≠ iter k 19782881 ∧
    iter k 4396690 ≠ iter k 39570209 ∧
    iter k 35179282 ≠ iter k 316613537 ∧
    iter k 70338322 ≠ iter k 633044897 ∧
    iter k 1125773074 ≠ iter k 10131957665 ∧
    iter k 9007296274 ≠ iter k 81065666465 ∧
    iter k 18008010514 ≠ iter k 162072094625 ∧
    iter k 576250474258 ≠ iter k 5186254268321 ∧
    iter k 498070013112082 ≠ iter k 4482630118008737 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1908
