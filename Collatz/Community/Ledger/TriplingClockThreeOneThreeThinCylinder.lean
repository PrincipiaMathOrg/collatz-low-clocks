import Collatz.Community.Ledger.TriplingClockThreeDepthSixReduction

/-! # Profile (3;1,3) on the thin cylinder `2^28 ∣ v+1`

Physical family of the row `(3;1,3)`: odd `u`, `v` with `27 u = 1 + 8 v`, parent `B = 2 u`
(`u = 59 + 144 k`, `v = 199 + 486 k`, `B = 118 mod 288`).  Write `v + 1 = 2^h w`.

* `u_side`: for `h ≥ 28` the shortcut orbit of `u` reaches `3^13 · 2^(h-27) · w + 1` after
  thirty steps, and `38` times that is below `2 u`; so the `38`-interval at the parent's own
  rank gives `P u ↔ P 1`.  At the landed `TriplingClockThreeDepthSixTree.rank` this is
  `u_side_rank`.
* `row_iff`: on that cylinder the callback row `P u ↔ P v` is therefore exactly `P v ↔ P 1`.
* `climb`, `climb_no_gate`: the first `h` orbit points of `v` are `3^j · 2^(h-j) · w − 1`; none
  of them is admitted (`≡ 1 mod 9`) and none is a reverse gate `9 c − 1` with `c ≡ 1 mod 9`,
  because `v ≡ 199 mod 486` forces `2^(h-2) w ≡ 5 mod 9`.

Nothing here closes the row.  It isolates its content on the thin cylinder: the label of the
tower point `2^h w − 1` must be compared with `P 1` using only the induction hypothesis below
`2 u = (16 v + 2)/27`, and the orbit of `v` offers no gate of the present grammar on its climb. -/

namespace CollatzConjecture.TriplingClockThreeOneThreeThinCylinder
open private double_label odd_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- Two shortcut steps: `3^j 2^m w + 1 → 3^(j+1) 2^(m-1) w + 2 → 3^(j+1) 2^(m-2) w + 1`. -/
private theorem pair {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {j m w : ℕ}
    (hm : 2 ≤ m) : P (3^j*2^m*w+1) ↔ P (3^(j+1)*2^(m-2)*w+1) := by
  obtain ⟨m',rfl⟩ : ∃ m', m=m'+2 := ⟨m-2,by omega⟩
  rw [show m'+2-2=m' by omega]
  set M := 3^j*2^m'*w with hM
  have e1 : 3^j*2^(m'+2)*w+1 = 2*(2*M)+1 := by rw [hM]; ring
  have e2 : 3^(j+1)*2^m'*w+1 = 3*M+1 := by rw [hM]; ring
  rw [e1,e2]
  have a : P (2*(2*M)+1) ↔ P (2*(3*M+1)) := odd_label hp (by omega) (by ring)
  exact a.trans (double_label hp _)

/-- The alternating descent: `2^m w + 1` shares its label with `3^j 2^(m-2j) w + 1`. -/
theorem descend {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) {m w : ℕ}
    (hm : 2*j+1 ≤ m) : P (2^m*w+1) ↔ P (3^j*2^(m-2*j)*w+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 2*j+1 ≤ m := by omega
    have h2 : 2 ≤ m-2*j := by omega
    have e : m-2*j-2 = m-2*(j+1) := by omega
    exact (ih h1).trans (by rw [← e]; exact pair hp h2)

/-- The first four shortcut steps of `u`, where `27 u + 7 = 2^(h+3) w`. -/
theorem head {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u h w : ℕ}
    (hu : 27*u+7 = 2^(h+3)*w) (hh : 2 ≤ h) : P u ↔ P (2^(h-1)*w+1) := by
  obtain ⟨e,rfl⟩ : ∃ e, h=e+2 := ⟨h-2,by omega⟩
  rw [show e+2-1=e+1 by omega]
  set C := 2^e*w with hC
  have e32 : 2^(e+2+3)*w = 32*C := by rw [hC]; ring
  have e2 : 2^(e+1)*w = 2*C := by rw [hC]; ring
  rw [e32] at hu
  rw [e2]
  obtain ⟨x1,hx1,h9⟩ : ∃ x1, 2*x1=3*u+1 ∧ 9*x1=16*C+1 := ⟨(3*u+1)/2,by omega,by omega⟩
  obtain ⟨x3,hx3⟩ : ∃ x3, 3*x3=4*C+1 := ⟨(4*C+1)/3,by omega⟩
  have s1 : P u ↔ P x1 := odd_label hp (by omega) hx1
  have s2 : P x1 ↔ P (2*x3) := odd_label hp (by omega) (by omega)
  have s3 : P (2*x3) ↔ P x3 := double_label hp _
  have s4 : P x3 ↔ P (2*C+1) := odd_label hp (by omega) (by omega)
  exact s1.trans (s2.trans (s3.trans s4))

/-- The thirty-step descent of the `u` side into the `38`-interval at the parent's own rank. -/
theorem u_side {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (shape : 27*u = 1+8*v) (hv : v+1 = 2^h*w) (hh : 28 ≤ h) (hw : 0 < w)
    (interval : ∀ n, 0 < n → 38*n < 2*u → (P n ↔ P 1)) : P u ↔ P 1 := by
  have hu : 27*u+7 = 2^(h+3)*w := by
    have : 2^(h+3)*w = 8*(2^h*w) := by rw [pow_add]; ring
    omega
  have first := head hp hu (by omega)
  have second := descend hp 13 (m:=h-1) (w:=w) (by omega)
  rw [show h-1-2*13 = h-27 by omega] at second
  have fee : 38*(3^13*2^(h-27)*w+1) < 2*u := by
    have big : 2^(h+3)*w = 1073741824*(2^(h-27)*w) := by
      rw [show h+3 = (h-27)+30 by omega,pow_add]; ring
    have pos : 0 < 2^(h-27)*w := by positivity
    have e : 3^13*2^(h-27)*w = 1594323*(2^(h-27)*w) := by norm_num [Nat.mul_assoc]
    rw [e]; rw [big] at hu
    omega
  exact first.trans (second.trans (interval _ (by positivity) fee))

/-- On the thin cylinder the callback row `P u ↔ P v` is exactly `P v ↔ P 1`. -/
theorem row_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (shape : 27*u = 1+8*v) (hv : v+1 = 2^h*w) (hh : 28 ≤ h) (hw : 0 < w)
    (interval : ∀ n, 0 < n → 38*n < 2*u → (P n ↔ P 1)) : (P u ↔ P v) ↔ (P v ↔ P 1) := by
  have h1 := u_side hp shape hv hh hw interval
  constructor
  · intro r; exact r.symm.trans h1
  · intro r; exact h1.trans r.symm

/-- The same at the landed depth-six rank: `Free (2u)` makes the parent's rank `2u`. -/
theorem u_side_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (shape : 27*u = 1+8*v) (hv : v+1 = 2^h*w) (hh : 28 ≤ h) (hw : 0 < w)
    (free : TriplingClockThreeDepthSixTree.Free (2*u))
    (below : TriplingAgreementBelowWith TriplingClockThreeDepthSixTree.rank P (2*u)) :
    P u ↔ P 1 := by
  apply u_side hp shape hv hh hw
  intro n pos fee
  apply TriplingClockThreeDepthSixTree.interval hp (TriplingChargedClassRank.prices _) below pos
  calc 38*n < 2*u := fee
    _ = TriplingClockThreeDepthSixTree.rank (2*u) := (TriplingChargedClassRank.rank_free free).symm

theorem row_iff_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (shape : 27*u = 1+8*v) (hv : v+1 = 2^h*w) (hh : 28 ≤ h) (hw : 0 < w)
    (free : TriplingClockThreeDepthSixTree.Free (2*u))
    (below : TriplingAgreementBelowWith TriplingClockThreeDepthSixTree.rank P (2*u)) :
    (P u ↔ P v) ↔ (P v ↔ P 1) := by
  have h1 := u_side_rank hp shape hv hh hw free below
  constructor
  · intro r; exact r.symm.trans h1
  · intro r; exact h1.trans r.symm

/-- The climb of the `v` side: `2^h w − 1` shares its label with `3^j 2^(h-j) w − 1`, `j ≤ h`. -/
theorem climb {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) {h w : ℕ}
    (hj : j ≤ h) (hw : 0 < w) : P (2^h*w-1) ↔ P (3^j*2^(h-j)*w-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨e,he⟩ : ∃ e, h-j = e+1 := ⟨h-j-1,by omega⟩
    rw [he, show h-(j+1) = e by omega]
    set M := 3^j*2^e*w with hM
    have pos : 0 < M := by rw [hM]; positivity
    have e1 : 3^j*2^(e+1)*w = 2*M := by rw [hM]; ring
    have e2 : 3^(j+1)*2^e*w = 3*M := by rw [hM]; ring
    rw [e1,e2]
    exact odd_label hp (by omega) (by omega)

/-- No orbit point `3^j 2^(h-j) w − 1`, `1 ≤ j ≤ h`, is an admitted parent or a reverse
gate `9 c − 1` with `c ≡ 1 mod 9`, when `v = 2^h w − 1 ≡ 199 mod 486`. -/
theorem climb_no_gate {h w j : ℕ} (hv : (2^h*w) % 486 = 200) (hj1 : 1 ≤ j) (hj : j ≤ h) :
    (3^j*2^(h-j)*w-1) % 9 ≠ 1 ∧
    ¬ ((3^j*2^(h-j)*w-1) % 81 = 8 ∧ ((3^j*2^(h-j)*w-1+1)/9) % 9 = 1) := by
  have h9 : (2^h*w) % 9 = 2 := by omega
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl|h
    · simp at hv
    · exact h
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ 4 ≤ j by omega) with rfl|rfl|rfl|hj4
  · obtain ⟨e,he⟩ : ∃ e, h = e+1 := ⟨h-1,by omega⟩
    subst he
    rw [show e+1-1 = e by omega]
    set X := 2^e*w with hX
    have eq : 2^(e+1)*w = 2*X := by rw [hX]; ring
    rw [eq] at h9
    have eq2 : 3^1*2^e*w = 3*X := by rw [hX]; ring
    rw [eq2]
    omega
  · obtain ⟨e,he⟩ : ∃ e, h = e+2 := ⟨h-2,by omega⟩
    subst he
    rw [show e+2-2 = e by omega]
    set Y := 2^e*w with hY
    have eq : 2^(e+2)*w = 4*Y := by rw [hY]; ring
    rw [eq] at h9
    have eq2 : 3^2*2^e*w = 9*Y := by rw [hY]; ring
    rw [eq2]
    omega
  · obtain ⟨e,he⟩ : ∃ e, h = e+3 := ⟨h-3,by omega⟩
    subst he
    rw [show e+3-3 = e by omega]
    set Z := 2^e*w with hZ
    have eq2 : 3^3*2^e*w = 27*Z := by rw [hZ]; ring
    rw [eq2]
    have pos : 0 < Z := by
      rw [hZ]
      have : 2^(e+3)*w = 8*(2^e*w) := by ring
      omega
    omega
  · obtain ⟨i,rfl⟩ : ∃ i, j = i+4 := ⟨j-4,by omega⟩
    set W := 3^i*2^(h-(i+4))*w with hW
    have eq2 : 3^(i+4)*2^(h-(i+4))*w = 81*W := by rw [hW]; ring
    rw [eq2]
    have pos : 0 < W := by rw [hW]; positivity
    omega

#print axioms u_side
#print axioms row_iff
#print axioms u_side_rank
#print axioms row_iff_rank
#print axioms climb
#print axioms climb_no_gate
end CollatzConjecture.TriplingClockThreeOneThreeThinCylinder
