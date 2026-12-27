set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1544.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1544, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1544 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1544.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1544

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










/-- Cell 0 at j = 1544: u = 0 + 1544*2 = 3088, B = 1778770, arrivals 70/97. -/
theorem cell0_arrivals :
    iter 70 1778770 = 1 ∧ iter 97 16008929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1778770 ↔ P 16008929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1778770 ≠ iter k 16008929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1544: u = 1 + 1544*4 = 6177, B = 3558034, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 3558034 = 1 ∧ iter 71 32022305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3558034 ↔ P 32022305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 150275. -/
theorem cell1_meet : iter 22 3558034 = iter 22 32022305 := by
  decide +kernel
/-- Cell 2 at j = 1544: u = 7 + 1544*8 = 12359, B = 7118866, arrivals 134/134. -/
theorem cell2_arrivals :
    iter 134 7118866 = 1 ∧ iter 134 64069793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7118866 ↔ P 64069793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 342866. -/
theorem cell2_meet : iter 44 7118866 = iter 44 64069793 := by
  decide +kernel
/-- Cell 3 at j = 1544: u = 11 + 1544*16 = 24715, B = 14235922, arrivals 211/211. -/
theorem cell3_arrivals :
    iter 211 14235922 = 1 ∧ iter 211 128123297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14235922 ↔ P 128123297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 2437838. -/
theorem cell3_meet : iter 39 14235922 = iter 39 128123297 := by
  decide +kernel
/-- Cell 4 at j = 1544: u = 19 + 1544*32 = 49427, B = 28470034, arrivals 193/74. -/
theorem cell4_arrivals :
    iter 193 28470034 = 1 ∧ iter 74 256230305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28470034 ↔ P 256230305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28470034 ≠ iter k 256230305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1544: u = 3 + 1544*64 = 98819, B = 56919826, arrivals 240/140. -/
theorem cell5_arrivals :
    iter 240 56919826 = 1 ∧ iter 140 512278433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56919826 ↔ P 512278433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 239, value 2. -/
theorem cell5_meet : iter 239 56919826 = iter 239 512278433 := by
  decide +kernel
/-- Cell 6 at j = 1544: u = 99 + 1544*128 = 197731, B = 113893138, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 113893138 = 1 ∧ iter 119 1025038241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113893138 ↔ P 1025038241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 10823159. -/
theorem cell6_meet : iter 24 113893138 = iter 24 1025038241 := by
  decide +kernel
/-- Cell 7 at j = 1544: u = 35 + 1544*256 = 395299, B = 227692306, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 227692306 = 1 ∧ iter 77 2049230753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227692306 ↔ P 2049230753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22794941. -/
theorem cell7_meet : iter 16 227692306 = iter 16 2049230753 := by
  decide +kernel
/-- Cell 8 at j = 1544: u = 419 + 1544*512 = 790947, B = 455585554, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 455585554 = 1 ∧ iter 89 4100269985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455585554 ↔ P 4100269985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 34207499. -/
theorem cell8_meet : iter 18 455585554 = iter 18 4100269985 := by
  decide +kernel
/-- Cell 9 at j = 1544: u = 675 + 1544*1024 = 1581731, B = 911077138, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 911077138 = 1 ∧ iter 122 8199694241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911077138 ↔ P 8199694241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 19239734. -/
theorem cell9_meet : iter 23 911077138 = iter 23 8199694241 := by
  decide +kernel
/-- Cell 10 at j = 1544: u = 163 + 1544*2048 = 3162275, B = 1821470482, arrivals 207/180. -/
theorem cell10_arrivals :
    iter 207 1821470482 = 1 ∧ iter 180 16393234337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1821470482 ↔ P 16393234337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1821470482 ≠ iter k 16393234337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1544: u = 1187 + 1544*4096 = 6325411, B = 3643436818, arrivals 181/181. -/
theorem cell11_arrivals :
    iter 181 3643436818 = 1 ∧ iter 181 32790931361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3643436818 ↔ P 32790931361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 2282294. -/
theorem cell11_meet : iter 36 3643436818 = iter 36 32790931361 := by
  decide +kernel
/-- Cell 12 at j = 1544: u = 7331 + 1544*8192 = 12655779, B = 7289728786, arrivals 182/193. -/
theorem cell12_arrivals :
    iter 182 7289728786 = 1 ∧ iter 193 65607559073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7289728786 ↔ P 65607559073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7289728786 ≠ iter k 65607559073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1544: u = 3235 + 1544*16384 = 25300131, B = 14572875538, arrivals 210/164. -/
theorem cell13_arrivals :
    iter 210 14572875538 = 1 ∧ iter 164 131155879841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14572875538 ↔ P 131155879841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 209, value 2. -/
theorem cell13_meet : iter 209 14572875538 = iter 209 131155879841 := by
  decide +kernel
/-- Cell 14 at j = 1544: u = 11427 + 1544*32768 = 50605219, B = 29148606226, arrivals 149/195. -/
theorem cell14_arrivals :
    iter 149 29148606226 = 1 ∧ iter 195 262337456033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29148606226 ↔ P 262337456033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 29148606226 = iter 194 262337456033 := by
  decide +kernel
/-- Cell 16 at j = 1544: u = 27811 + 1544*131072 = 202402979, B = 116584115986, arrivals 151/186. -/
theorem cell16_arrivals :
    iter 151 116584115986 = 1 ∧ iter 186 1049257043873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116584115986 ↔ P 1049257043873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116584115986 ≠ iter k 1049257043873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1544: u = 224419 + 1544*262144 = 404974755, B = 233265458962, arrivals 149/282. -/
theorem cell17_arrivals :
    iter 149 233265458962 = 1 ∧ iter 282 2099389130657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233265458962 ↔ P 2099389130657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 233265458962 ≠ iter k 2099389130657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1544: u = 93347 + 1544*524288 = 809594019, B = 466326155026, arrivals 88/131. -/
theorem cell18_arrivals :
    iter 88 466326155026 = 1 ∧ iter 131 4196935395233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466326155026 ↔ P 4196935395233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 466326155026 ≠ iter k 4196935395233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1544: u = 409824419 + 1544*452984832 = 699818405027, B = 403095401295634, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 403095401295634 = 1 ∧ iter 220 3627858611660705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403095401295634 ↔ P 3627858611660705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 1484534. -/
theorem cell28_meet : iter 93 403095401295634 = iter 93 3627858611660705 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1544: [0, 4, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1778770 ≠ iter k 16008929 ∧
    iter k 28470034 ≠ iter k 256230305 ∧
    iter k 1821470482 ≠ iter k 16393234337 ∧
    iter k 7289728786 ≠ iter k 65607559073 ∧
    iter k 116584115986 ≠ iter k 1049257043873 ∧
    iter k 233265458962 ≠ iter k 2099389130657 ∧
    iter k 466326155026 ≠ iter k 4196935395233 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1544
