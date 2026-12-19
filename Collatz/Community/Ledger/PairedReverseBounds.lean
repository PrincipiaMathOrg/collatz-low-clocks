import Collatz.Community.Ledger.ShortcutBasics

/-!
# Simultaneous bounds at an S46 reverse contact

Transfer a failed B(q) along successive turns of the minus-five cycle.
At each selected address BOTH premises for the same label have much
smaller preimages on the minus-one ray. Two consecutive missed purchases
control even the price which skips powers of three. A separate C(v)
test uses the paid B(v) for its second premise.
-/

namespace CollatzConjecture.PairedReverseBounds
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

variable {P : ℕ → Prop} {q v m u c w : ℕ}

private theorem ray (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b x y : ℕ}
    (i j : ℕ) (pos : 0 < v) (lo : x ≤ a) (hi : y ≤ b)
    (pa : 2^i ∣ a) (pb : 2^j ∣ b)
    (meet : shortcutStep^[i] (a-x) = shortcutStep^[j] (b-y))
    (slope : shortcutSlope i (a-x) * (a/2^i) = shortcutSlope j (b-y) * (b/2^j)) :
    P (a*v-x) ↔ P (b*v-y) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply invariantLabel_of_meet inv (i:=i) (j:=j)
  rw [Nat.mul_succ, Nat.mul_succ,
    show a*t+a-x = a-x+a*t by omega, show b*t+b-y = b-y+b*t by omega,
    shortcutIterate_add_mul_of_dvd pa, shortcutIterate_add_mul_of_dvd pb,meet,slope]

/-- A first missing C(v) supplies a specific two-premise call.
    The licence can be the full earlier-call predicate. -/
theorem c_call (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0 < v)
    (first : ∀ n, 0 < n → n < m → P n)
    (bv : P (2^63*v-5)) (cv : ¬P (2^67*v-17))
    (L : ℕ → Prop) (size : ∀ r, L r → r < 144*m)
    (join : ∀ r, r%2=1 → L r → P r → P (3*r) → P (6*r+1)) :
    ¬L (31984074033670914048*v-3) := by
  intro lic
  have h := size _ lic
  let r := 31984074033670914048*v-3
  have a : P r ↔ P (2^47*v-1) := by
    unfold r
    exact ray inv 3 28 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have b : P (3*r) ↔ P (2^63*v-5) := by
    rw [show 3*r = 95952222101012742144*v-9 by unfold r; omega]
    exact ray inv 7 48 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have g : P (6*r+1) ↔ P (2^67*v-17) := by
    rw [show 6*r+1 = 191904444202025484288*v-17 by unfold r; omega]
    exact ray inv 0 44 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  exact cv (g.mp (join r (by unfold r; omega) lic
    (a.mpr (first _ (by omega) (by omega))) (b.mpr bv)))

private theorem high_cut
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1))
    {r s t : ℕ} (odd : r%2=1) (unit : r%3=2)
    (lo : 0<s ∧ 144*s ≤ r) (hi : 0<t ∧ 144*t ≤ r)
    (one : P r ↔ P s) (two : P (3*r) ↔ P t)
    (target : P (6*r+1) ↔ P (2^63*q-5)) :
    m ≤ r → u ≤ r ∧ (u=r ∨ c ≤ r) := by
  intro mr
  have no : ¬(r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) := by
    intro e
    have h : r<144*m := by rcases e with e|⟨_,e⟩ <;> omega
    exact fail (target.mp (buy r odd mr e (one.mpr (first _ lo.1 (by omega)))
      (two.mpr (first _ hi.1 (by omega)))))
  refine ⟨by omega,?_⟩
  by_cases eq : u=r
  · exact .inl eq
  right
  apply Nat.le_of_not_gt
  intro lt
  apply no
  refine .inr ⟨?_,lt⟩
  rintro (_|k)
  · simpa using eq
  rw [pow_succ', Nat.mul_assoc]
  omega

private theorem cut7 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 3505953353861431296*q-1 → u ≤ 3505953353861431296*q-1 ∧ (u=3505953353861431296*q-1 ∨ c ≤ 3505953353861431296*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^54*q-1) (t:=2^53*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 13 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(3505953353861431296*q-1) = 10517860061584293888*q-3 by omega]
    exact ray inv 3 15 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(3505953353861431296*q-1)+1 = 21035720123168587776*q-5 by omega]
    exact ray inv 0 21 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut8 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 3944197523094110208*q-1 → u ≤ 3944197523094110208*q-1 ∧ (u=3944197523094110208*q-1 ∨ c ≤ 3944197523094110208*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^53*q-1) (t:=2^52*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 15 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(3944197523094110208*q-1) = 11832592569282330624*q-3 by omega]
    exact ray inv 3 17 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(3944197523094110208*q-1)+1 = 23665185138564661248*q-5 by omega]
    exact ray inv 0 24 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut9 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 4437222213480873984*q-1 → u ≤ 4437222213480873984*q-1 ∧ (u=4437222213480873984*q-1 ∨ c ≤ 4437222213480873984*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^52*q-1) (t:=2^51*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 17 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(4437222213480873984*q-1) = 13311666640442621952*q-3 by omega]
    exact ray inv 3 19 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(4437222213480873984*q-1)+1 = 26623333280885243904*q-5 by omega]
    exact ray inv 0 27 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut10 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 4991874990165983232*q-1 → u ≤ 4991874990165983232*q-1 ∧ (u=4991874990165983232*q-1 ∨ c ≤ 4991874990165983232*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^51*q-1) (t:=2^50*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 19 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(4991874990165983232*q-1) = 14975624970497949696*q-3 by omega]
    exact ray inv 3 21 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(4991874990165983232*q-1)+1 = 29951249940995899392*q-5 by omega]
    exact ray inv 0 30 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut11 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 5615859363936731136*q-1 → u ≤ 5615859363936731136*q-1 ∧ (u=5615859363936731136*q-1 ∨ c ≤ 5615859363936731136*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^50*q-1) (t:=2^49*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 21 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(5615859363936731136*q-1) = 16847578091810193408*q-3 by omega]
    exact ray inv 3 23 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(5615859363936731136*q-1)+1 = 33695156183620386816*q-5 by omega]
    exact ray inv 0 33 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut12 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 6317841784428822528*q-1 → u ≤ 6317841784428822528*q-1 ∧ (u=6317841784428822528*q-1 ∨ c ≤ 6317841784428822528*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^49*q-1) (t:=2^48*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 23 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(6317841784428822528*q-1) = 18953525353286467584*q-3 by omega]
    exact ray inv 3 25 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(6317841784428822528*q-1)+1 = 37907050706572935168*q-5 by omega]
    exact ray inv 0 36 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut13 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 7107572007482425344*q-1 → u ≤ 7107572007482425344*q-1 ∧ (u=7107572007482425344*q-1 ∨ c ≤ 7107572007482425344*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^48*q-1) (t:=2^47*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 25 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(7107572007482425344*q-1) = 21322716022447276032*q-3 by omega]
    exact ray inv 3 27 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(7107572007482425344*q-1)+1 = 42645432044894552064*q-5 by omega]
    exact ray inv 0 39 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut14 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 7996018508417728512*q-1 → u ≤ 7996018508417728512*q-1 ∧ (u=7996018508417728512*q-1 ∨ c ≤ 7996018508417728512*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^47*q-1) (t:=2^46*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 27 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(7996018508417728512*q-1) = 23988055525253185536*q-3 by omega]
    exact ray inv 3 29 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(7996018508417728512*q-1)+1 = 47976111050506371072*q-5 by omega]
    exact ray inv 0 42 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut15 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 8995520821969944576*q-1 → u ≤ 8995520821969944576*q-1 ∧ (u=8995520821969944576*q-1 ∨ c ≤ 8995520821969944576*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^46*q-1) (t:=2^45*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 29 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(8995520821969944576*q-1) = 26986562465909833728*q-3 by omega]
    exact ray inv 3 31 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(8995520821969944576*q-1)+1 = 53973124931819667456*q-5 by omega]
    exact ray inv 0 45 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut16 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 10119960924716187648*q-1 → u ≤ 10119960924716187648*q-1 ∧ (u=10119960924716187648*q-1 ∨ c ≤ 10119960924716187648*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^45*q-1) (t:=2^44*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 31 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(10119960924716187648*q-1) = 30359882774148562944*q-3 by omega]
    exact ray inv 3 33 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(10119960924716187648*q-1)+1 = 60719765548297125888*q-5 by omega]
    exact ray inv 0 48 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

private theorem cut17 (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    m ≤ 11384956040305711104*q-1 → u ≤ 11384956040305711104*q-1 ∧ (u=11384956040305711104*q-1 ∨ c ≤ 11384956040305711104*q-1) := by
  apply high_cut first fail uc cc buy (s:=2^44*q-1) (t:=2^43*q-1)
    (by omega) (by omega) (by omega) (by omega)
  · exact ray inv 0 33 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(11384956040305711104*q-1) = 34154868120917133312*q-3 by omega]
    exact ray inv 3 35 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(11384956040305711104*q-1)+1 = 68309736241834266624*q-5 by omega]
    exact ray inv 0 51 p (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)


/-- Either the first two fixed prices already bound u and c, or they
    fit within 9/8 and 81/64 of the first omission, respectively. -/
theorem simultaneous (inv : ∀ n, P n ↔ P (shortcutStep n)) (p : 0<q)
    (first : ∀ n, 0 < n → n < m → P n)
    (fail : ¬P (2^63*q-5)) (uc : u ≤ 144*m) (cc : c ≤ 144*m)
    (buy : ∀ r, r%2=1 → m ≤ r → (r<u ∨ ((∀ k : ℕ, 3^k*u ≠ r) ∧ r<c)) →
      P r → P (3*r) → P (6*r+1)) :
    (u < 3505953353861431296*q ∧ c < 3944197523094110208*q) ∨
    (8*(u+1) ≤ 9*m ∧ 64*(c+1) ≤ 81*m) := by
  have lim : m ≤ 2^63*q-5 := le_of_not_gt fun lt => fail (first _ (by omega) lt)
  by_cases h7 : m ≤ 3505953353861431296*q-1
  · have x := cut7 inv p first fail uc cc buy h7
    have y := cut8 inv p first fail uc cc buy (by omega)
    left
    omega
  by_cases h8 : m ≤ 3944197523094110208*q-1
  · have x := cut8 inv p first fail uc cc buy h8
    have y := cut9 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h9 : m ≤ 4437222213480873984*q-1
  · have x := cut9 inv p first fail uc cc buy h9
    have y := cut10 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h10 : m ≤ 4991874990165983232*q-1
  · have x := cut10 inv p first fail uc cc buy h10
    have y := cut11 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h11 : m ≤ 5615859363936731136*q-1
  · have x := cut11 inv p first fail uc cc buy h11
    have y := cut12 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h12 : m ≤ 6317841784428822528*q-1
  · have x := cut12 inv p first fail uc cc buy h12
    have y := cut13 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h13 : m ≤ 7107572007482425344*q-1
  · have x := cut13 inv p first fail uc cc buy h13
    have y := cut14 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h14 : m ≤ 7996018508417728512*q-1
  · have x := cut14 inv p first fail uc cc buy h14
    have y := cut15 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h15 : m ≤ 8995520821969944576*q-1
  · have x := cut15 inv p first fail uc cc buy h15
    have y := cut16 inv p first fail uc cc buy (by omega)
    right
    omega
  by_cases h16 : m ≤ 10119960924716187648*q-1
  · have x := cut16 inv p first fail uc cc buy h16
    have y := cut17 inv p first fail uc cc buy (by omega)
    right
    omega
  omega


/-- On the right family the two premises meet the very same endpoint. -/
theorem right_transfer (inv : ∀ n, P n ↔ P (shortcutStep n)) (pos : 0 < q) :
    let r := 7278153735662003552256*q-561
    r%2=1 ∧ (P r ↔ P (9223372036854775808*q-5)) ∧
    (P (3*r) ↔ P (9223372036854775808*q-5)) ∧
    (P (6*r+1) ↔ P (147573952589676412928*q-17)) := by
  dsimp only
  refine ⟨by omega,?_,?_,?_⟩
  · exact ray inv 19 49 pos (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(7278153735662003552256*q-561) = 21834461206986010656768*q-1683 by omega]
    exact ray inv 19 49 pos (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(7278153735662003552256*q-561)+1 = 43668922413972021313536*q-3365 by omega]
    exact ray inv 34 67 pos (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

/-- On the left family the two premises meet the very same endpoint. -/
theorem left_transfer (inv : ∀ n, P n ↔ P (shortcutStep n)) (pos : 0 < q) :
    let r := 43081154812249267765248*q-5417
    r%2=1 ∧ (P r ↔ P (1099511627776*q-1)) ∧
    (P (3*r) ↔ P (1099511627776*q-1)) ∧
    (P (6*r+1) ↔ P (9223372036854775808*q-5)) := by
  dsimp only
  refine ⟨by omega,?_,?_,?_⟩
  · exact ray inv 52 39 pos (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 3*(43081154812249267765248*q-5417) = 129243464436747803295744*q-16251 by omega]
    exact ray inv 52 39 pos (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · rw [show 6*(43081154812249267765248*q-5417)+1 = 258486928873495606591488*q-32501 by omega]
    exact ray inv 28 37 pos (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

#print axioms c_call
#print axioms simultaneous
#print axioms right_transfer
#print axioms left_transfer
end CollatzConjecture.PairedReverseBounds
