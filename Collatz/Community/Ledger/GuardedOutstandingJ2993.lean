set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2993.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2993, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2993 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2993.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2993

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










/-- Cell 0 at j = 2993: u = 0 + 2993*2 = 5986, B = 3448018, arrivals 106/182. -/
theorem cell0_arrivals :
    iter 106 3448018 = 1 ∧ iter 182 31032161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3448018 ↔ P 31032161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3448018 = iter 181 31032161 := by
  decide +kernel
/-- Cell 1 at j = 2993: u = 1 + 2993*4 = 11973, B = 6896530, arrivals 191/156. -/
theorem cell1_arrivals :
    iter 191 6896530 = 1 ∧ iter 156 62068769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6896530 ↔ P 62068769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6896530 ≠ iter k 62068769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2993: u = 7 + 2993*8 = 23951, B = 13795858, arrivals 146/184. -/
theorem cell2_arrivals :
    iter 146 13795858 = 1 ∧ iter 184 124162721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13795858 ↔ P 124162721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 13795858 = iter 183 124162721 := by
  decide +kernel
/-- Cell 3 at j = 2993: u = 11 + 2993*16 = 47899, B = 27589906, arrivals 185/185. -/
theorem cell3_arrivals :
    iter 185 27589906 = 1 ∧ iter 185 248309153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27589906 ↔ P 248309153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 22703915. -/
theorem cell3_meet : iter 51 27589906 = iter 51 248309153 := by
  decide +kernel
/-- Cell 4 at j = 2993: u = 19 + 2993*32 = 95795, B = 55178002, arrivals 186/186. -/
theorem cell4_arrivals :
    iter 186 55178002 = 1 ∧ iter 186 496602017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55178002 ↔ P 496602017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 49214. -/
theorem cell4_meet : iter 45 55178002 = iter 45 496602017 := by
  decide +kernel
/-- Cell 5 at j = 2993: u = 3 + 2993*64 = 191555, B = 110335762, arrivals 187/149. -/
theorem cell5_arrivals :
    iter 187 110335762 = 1 ∧ iter 149 993021857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110335762 ↔ P 993021857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 110335762 = iter 186 993021857 := by
  decide +kernel
/-- Cell 6 at j = 2993: u = 99 + 2993*128 = 383203, B = 220725010, arrivals 234/234. -/
theorem cell6_arrivals :
    iter 234 220725010 = 1 ∧ iter 234 1986525089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220725010 ↔ P 1986525089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 13983527. -/
theorem cell6_meet : iter 23 220725010 = iter 23 1986525089 := by
  decide +kernel
/-- Cell 7 at j = 2993: u = 35 + 2993*256 = 766243, B = 441356050, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 441356050 = 1 ∧ iter 143 3972204449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441356050 ↔ P 3972204449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 66278162. -/
theorem cell7_meet : iter 17 441356050 = iter 17 3972204449 := by
  decide +kernel
/-- Cell 8 at j = 2993: u = 419 + 2993*512 = 1532835, B = 882913042, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 882913042 = 1 ∧ iter 114 7946217377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882913042 ↔ P 7946217377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 74579906. -/
theorem cell8_meet : iter 21 882913042 = iter 21 7946217377 := by
  decide +kernel
/-- Cell 9 at j = 2993: u = 675 + 2993*1024 = 3065507, B = 1765732114, arrivals 80/80. -/
theorem cell9_arrivals :
    iter 80 1765732114 = 1 ∧ iter 80 15891589025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1765732114 ↔ P 15891589025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 74575937. -/
theorem cell9_meet : iter 22 1765732114 = iter 22 15891589025 := by
  decide +kernel
/-- Cell 10 at j = 2993: u = 163 + 2993*2048 = 6129827, B = 3530780434, arrivals 146/219. -/
theorem cell10_arrivals :
    iter 146 3530780434 = 1 ∧ iter 219 31777023905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3530780434 ↔ P 31777023905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3530780434 ≠ iter k 31777023905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2993: u = 1187 + 2993*4096 = 12260515, B = 7062056722, arrivals 193/201. -/
theorem cell11_arrivals :
    iter 193 7062056722 = 1 ∧ iter 201 63558510497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7062056722 ↔ P 63558510497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7062056722 = iter 200 63558510497 := by
  decide +kernel
/-- Cell 12 at j = 2993: u = 7331 + 2993*8192 = 24525987, B = 14126968594, arrivals 156/194. -/
theorem cell12_arrivals :
    iter 156 14126968594 = 1 ∧ iter 194 127142717345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14126968594 ↔ P 127142717345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14126968594 = iter 193 127142717345 := by
  decide +kernel
/-- Cell 13 at j = 2993: u = 3235 + 2993*16384 = 49040547, B = 28247355154, arrivals 195/222. -/
theorem cell13_arrivals :
    iter 195 28247355154 = 1 ∧ iter 222 254226196385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28247355154 ↔ P 254226196385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28247355154 ≠ iter k 254226196385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2993: u = 11427 + 2993*32768 = 98086051, B = 56497565458, arrivals 166/223. -/
theorem cell14_arrivals :
    iter 166 56497565458 = 1 ∧ iter 223 508478089121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56497565458 ↔ P 508478089121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56497565458 ≠ iter k 508478089121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2993: u = 27811 + 2993*131072 = 392326307, B = 225979952914, arrivals 263/171. -/
theorem cell16_arrivals :
    iter 263 225979952914 = 1 ∧ iter 171 2033819576225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225979952914 ↔ P 2033819576225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 262, value 2. -/
theorem cell16_meet : iter 262 225979952914 = iter 262 2033819576225 := by
  decide +kernel
/-- Cell 17 at j = 2993: u = 224419 + 2993*262144 = 784821411, B = 452057132818, arrivals 161/199. -/
theorem cell17_arrivals :
    iter 161 452057132818 = 1 ∧ iter 199 4068514195361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452057132818 ↔ P 4068514195361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 452057132818 = iter 198 4068514195361 := by
  decide +kernel
/-- Cell 18 at j = 2993: u = 93347 + 2993*524288 = 1569287331, B = 903909502738, arrivals 227/154. -/
theorem cell18_arrivals :
    iter 227 903909502738 = 1 ∧ iter 154 8135185524641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903909502738 ↔ P 8135185524641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 903909502738 ≠ iter k 8135185524641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2993: u = 409824419 + 2993*452984832 = 1356193426595, B = 781167413718802, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 781167413718802 = 1 ∧ iter 270 7030506723469217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781167413718802 ↔ P 7030506723469217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 619311857177. -/
theorem cell28_meet : iter 42 781167413718802 = iter 42 7030506723469217 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2993: [1, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6896530 ≠ iter k 62068769 ∧
    iter k 3530780434 ≠ iter k 31777023905 ∧
    iter k 28247355154 ≠ iter k 254226196385 ∧
    iter k 56497565458 ≠ iter k 508478089121 ∧
    iter k 903909502738 ≠ iter k 8135185524641 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2993
