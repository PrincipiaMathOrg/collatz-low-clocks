set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2956.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2956, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2956 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2956.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2956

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










/-- Cell 0 at j = 2956: u = 0 + 2956*2 = 5912, B = 3405394, arrivals 79/90. -/
theorem cell0_arrivals :
    iter 79 3405394 = 1 ∧ iter 90 30648545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3405394 ↔ P 30648545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3405394 ≠ iter k 30648545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2956: u = 1 + 2956*4 = 11825, B = 6811282, arrivals 91/88. -/
theorem cell1_arrivals :
    iter 91 6811282 = 1 ∧ iter 88 61301537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6811282 ↔ P 61301537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6811282 ≠ iter k 61301537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2956: u = 7 + 2956*8 = 23655, B = 13625362, arrivals 92/165. -/
theorem cell2_arrivals :
    iter 92 13625362 = 1 ∧ iter 165 122628257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13625362 ↔ P 122628257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13625362 ≠ iter k 122628257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2956: u = 11 + 2956*16 = 47307, B = 27248914, arrivals 212/166. -/
theorem cell3_arrivals :
    iter 212 27248914 = 1 ∧ iter 166 245240225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27248914 ↔ P 245240225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 211, value 2. -/
theorem cell3_meet : iter 211 27248914 = iter 211 245240225 := by
  decide +kernel
/-- Cell 4 at j = 2956: u = 19 + 2956*32 = 94611, B = 54496018, arrivals 121/159. -/
theorem cell4_arrivals :
    iter 121 54496018 = 1 ∧ iter 159 490464161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54496018 ↔ P 490464161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 54496018 = iter 158 490464161 := by
  decide +kernel
/-- Cell 5 at j = 2956: u = 3 + 2956*64 = 189187, B = 108971794, arrivals 144/149. -/
theorem cell5_arrivals :
    iter 144 108971794 = 1 ∧ iter 149 980746145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108971794 ↔ P 980746145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108971794 ≠ iter k 980746145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2956: u = 99 + 2956*128 = 378467, B = 217997074, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 217997074 = 1 ∧ iter 131 1961973665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217997074 ↔ P 1961973665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 12276182. -/
theorem cell6_meet : iter 20 217997074 = iter 20 1961973665 := by
  decide +kernel
/-- Cell 7 at j = 2956: u = 35 + 2956*256 = 756771, B = 435900178, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 435900178 = 1 ∧ iter 151 3923101601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435900178 ↔ P 3923101601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43639238. -/
theorem cell7_meet : iter 16 435900178 = iter 16 3923101601 := by
  decide +kernel
/-- Cell 8 at j = 2956: u = 419 + 2956*512 = 1513891, B = 872001298, arrivals 98/152. -/
theorem cell8_arrivals :
    iter 98 872001298 = 1 ∧ iter 152 7848011681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872001298 ↔ P 7848011681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 872001298 = iter 151 7848011681 := by
  decide +kernel
/-- Cell 9 at j = 2956: u = 675 + 2956*1024 = 3027619, B = 1743908626, arrivals 172/218. -/
theorem cell9_arrivals :
    iter 172 1743908626 = 1 ∧ iter 218 15695177633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1743908626 ↔ P 15695177633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1743908626 = iter 217 15695177633 := by
  decide +kernel
/-- Cell 10 at j = 2956: u = 163 + 2956*2048 = 6054051, B = 3487133458, arrivals 70/276. -/
theorem cell10_arrivals :
    iter 70 3487133458 = 1 ∧ iter 276 31384201121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3487133458 ↔ P 31384201121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 275, value 2. -/
theorem cell10_meet : iter 275 3487133458 = iter 275 31384201121 := by
  decide +kernel
/-- Cell 11 at j = 2956: u = 1187 + 2956*4096 = 12108963, B = 6974762770, arrivals 101/150. -/
theorem cell11_arrivals :
    iter 101 6974762770 = 1 ∧ iter 150 62772864929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6974762770 ↔ P 62772864929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6974762770 ≠ iter k 62772864929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2956: u = 7331 + 2956*8192 = 24222883, B = 13952380690, arrivals 129/151. -/
theorem cell12_arrivals :
    iter 129 13952380690 = 1 ∧ iter 151 125571426209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13952380690 ↔ P 125571426209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 13952380690 = iter 150 125571426209 := by
  decide +kernel
/-- Cell 13 at j = 2956: u = 3235 + 2956*16384 = 48434339, B = 27898179346, arrivals 176/130. -/
theorem cell13_arrivals :
    iter 176 27898179346 = 1 ∧ iter 130 251083614113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27898179346 ↔ P 251083614113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27898179346 = iter 175 251083614113 := by
  decide +kernel
/-- Cell 14 at j = 2956: u = 11427 + 2956*32768 = 96873635, B = 55799213842, arrivals 139/153. -/
theorem cell14_arrivals :
    iter 139 55799213842 = 1 ∧ iter 153 502192924577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55799213842 ↔ P 502192924577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 55799213842 = iter 152 502192924577 := by
  decide +kernel
/-- Cell 16 at j = 2956: u = 27811 + 2956*131072 = 387476643, B = 223186546450, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 223186546450 = 1 ∧ iter 133 2008678918049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223186546450 ↔ P 2008678918049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 377904548. -/
theorem cell16_meet : iter 52 223186546450 = iter 52 2008678918049 := by
  decide +kernel
/-- Cell 17 at j = 2956: u = 224419 + 2956*262144 = 775122083, B = 446470319890, arrivals 134/237. -/
theorem cell17_arrivals :
    iter 134 446470319890 = 1 ∧ iter 237 4018232879009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446470319890 ↔ P 4018232879009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 446470319890 ≠ iter k 4018232879009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2956: u = 93347 + 2956*524288 = 1549888675, B = 892735876882, arrivals 227/284. -/
theorem cell18_arrivals :
    iter 227 892735876882 = 1 ∧ iter 284 8034622891937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892735876882 ↔ P 8034622891937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 892735876882 ≠ iter k 8034622891937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2956: u = 409824419 + 2956*452984832 = 1339432987811, B = 771513400979218, arrivals 197/335. -/
theorem cell28_arrivals :
    iter 197 771513400979218 = 1 ∧ iter 335 6943620608812961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771513400979218 ↔ P 6943620608812961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 334, value 2. -/
theorem cell28_meet : iter 334 771513400979218 = iter 334 6943620608812961 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2956: [0, 1, 2, 5, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3405394 ≠ iter k 30648545 ∧
    iter k 6811282 ≠ iter k 61301537 ∧
    iter k 13625362 ≠ iter k 122628257 ∧
    iter k 108971794 ≠ iter k 980746145 ∧
    iter k 6974762770 ≠ iter k 62772864929 ∧
    iter k 446470319890 ≠ iter k 4018232879009 ∧
    iter k 892735876882 ≠ iter k 8034622891937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2956
