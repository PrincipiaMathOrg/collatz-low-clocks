import Collatz.Community.Ledger.PairedOrbitCover
import Collatz.Community.Ledger.PairedWindowLimit

/-! Earlier joins obtained by moving backwards along the −17 cycle. -/
namespace CollatzConjecture.PairedWindow

private theorem down_cycle {P : ℕ → Prop} (i : ∀ n, P n ↔ P (shortcutStep n))
    {z : ℕ} (p : 0 < z) : P (6*(2048*z)-17) ↔ P (6*(2187*z)-17) := by
  obtain ⟨n,rfl⟩ : ∃ n, z=n+1 := ⟨z-1,by omega⟩
  rw [show 6*(2048*(n+1))-17=12271+12288*n by omega,
      show 6*(2187*(n+1))-17=13105+13122*n by omega]
  refine shortcutLabel_add_mul_of_eq i (k:=11) (u:=6) (c:=7) ?_ ?_ ?_ ?_ n
  all_goals decide +kernel

/-- A backwards step does not require any bit divisibility of the initial u+3. -/
theorem down_chain {P : ℕ → Prop} (i : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) {z : ℕ} (p : 0 < z) :
    P (6*(2048^j*z)-17) ↔ P (6*(2187^j*z)-17) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc 2048,down_cycle i (Nat.mul_pos (Nat.pow_pos (by decide)) p),
      show 2187*(2048^j*z)=2048^j*(2187*z) by ring, ih (Nat.mul_pos (by decide) p),
      pow_succ (2187:ℕ),mul_assoc (2187^j)]

/-- Every available backward shift must still lie above the first omission. -/
theorem down_bound {P : ℕ → Prop} {m u z j : ℕ} (i : ∀ n, P n ↔ P (shortcutStep n))
    (early : ∀ y, 0 < y → y < m → P y) (miss : ¬P (6*u+1))
    (eq : u+3=2187^j*z) : m+17 ≤ 6*(2048^j*z) := by
  have p : 0 < z := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at eq
    omega
  have h : 3 ≤ 2048^j*z := by
    cases j with
    | zero =>
      simp only [pow_zero,one_mul] at eq ⊢
      omega
    | succ j =>
      have q : 0<2048^j*z := Nat.mul_pos (Nat.pow_pos (by decide)) p
      rw [pow_succ',mul_assoc]
      omega
  by_contra! small
  apply miss
  rw [show 6*u+1=6*(2187^j*z)-17 by omega,← down_chain i j p]
  exact early _ (by omega) (by omega)

/-- The first downward join is above m once 29 backward cycles are available. -/
theorem down_cover {P : ℕ → Prop} {m u : ℕ} (i : ∀ n, P n ↔ P (shortcutStep n))
    (early : ∀ y, 0 < y → y < m → P y) (miss : ¬P (6*u+1))
    (deep : 3^203 ∣ u+3) : m ≤ 2048*((u+3)/2187)-3 := by
  obtain ⟨z,eq⟩ := deep
  change u+3=2187^29*z at eq
  have b := down_bound i early miss eq
  have a := Nat.mul_le_mul_right z
    (show 6*2048^29 ≤ (2048:ℕ)*2187^28 by decide +kernel)
  rw [eq,pow_succ' (2187:ℕ) 28,mul_assoc 2187,Nat.mul_div_cancel_left _ (by decide)]
  rw [mul_assoc,mul_assoc 2048] at a
  omega

/-- At the shifted join t = 2¹¹·3⁵D−3 the first input is paid from 2¹⁴D−1.
The second input meets 2¹⁹D−5. Neither comparison needs a gap between u and c. -/
theorem down_middle {P : ℕ → Prop} {m u w D : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*u+1)) (size : u+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → (r < w ∨ (m≤r ∧ r < u)) → P r → P (3*r) → P (6*r+1))
    (eq : u+3=3^12*D)
    (cover : 2048*((u+3)/2187)-3 < w ∨ m ≤ 2048*((u+3)/2187)-3) :
    ¬P (2^19*D-5) := by
  change u+3=531441*D at eq
  obtain ⟨n,rfl⟩ : ∃ n, D=n+1 := ⟨D-1,by omega⟩
  let t := 497661+497664*n
  have step : P (6*t+1) ↔ P (6*u+1) := by
    rw [show 6*t+1=6*(2048*(243*(n+1)))-17 by unfold t; omega,
        show 6*u+1=6*(2187*(243*(n+1)))-17 by omega]
    exact down_cycle i (by omega)
  have base : P t ↔ P (186623+186624*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=3) (u:=62208) (c:=1) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have low : P (16383+16384*n) ↔ P (186623+186624*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=6) (u:=256) (c:=6) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have triple : P (1492983+1492992*n) ↔ P (1259705+1259712*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=5) (u:=46656) (c:=3) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have last : P (524283+524288*n) ↔ P (1259705+1259712*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=13) (u:=64) (c:=9) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  intro paid
  apply miss
  apply step.mp
  apply join t (by unfold t; omega) (by unfold t; omega)
  · exact base.mpr (low.mp (early _ (by omega) (by omega)))
  rw [show 3*t=1492983+1492992*n by unfold t; omega,triple,←last]
  rwa [show 524283+524288*n=2^19*(n+1)-5 by omega]

/-- A ticket from a downward shift. The only geometric exception is w ≤ t < m. -/
theorem buy_down {P : ℕ → Prop} {m u w D k : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*u+1)) (size : u+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → (r < w ∨ (m≤r ∧ r < u)) → P r → P (3*r) → P (6*r+1))
    (eq : u+3=3^12*D)
    (cover : 2048*((u+3)/2187)-3 < w ∨ m ≤ 2048*((u+3)/2187)-3)
    (nine : 9^k ∣ D) (bits : 2^44 ∣ 8^k*(D/9^k)) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) := by
  have h := down_middle i early miss size join eq cover
  have e : (2:ℕ)^19*D-3+3=2^19*D := by omega
  apply ticket (u:=2^19*D-3) (k:=k) i
  · rwa [show 2^19*D-3-2=2^19*D-5 by omega]
  · omega
  · rw [e];exact dvd_mul_of_dvd_right nine _
  rw [e,Nat.mul_div_assoc _ nine,mul_left_comm,show (2:ℕ)^63=2^19*2^44 by decide]
  exact Nat.mul_dvd_mul_left _ bits

#print axioms buy_down
#print axioms down_cover
end CollatzConjecture.PairedWindow

/-! Five consecutive shifts save two trits at the least witness. -/
namespace CollatzConjecture.PairedWindow

/-- Shift four times before applying the join. The fifth shift is the only one
requiring eligibility. The first four already supply all 44 extra bits. -/
theorem buy_down_40 {P : ℕ → Prop} {m v w : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*v+1)) (size : v+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → (r < w ∨ (m≤r ∧ r < v)) → P r → P (3*r) → P (6*r+1))
    (deep : 3^40 ∣ v+3)
    (cover : 2048^5*((v+3)/2187^5)-3 < w ∨ m ≤ 2048^5*((v+3)/2187^5)-3) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) := by
  obtain ⟨z,e⟩ := deep
  have h : 0 < z := by omega
  have a : v+3=2187^4*(3^12*z) := by rw [←mul_assoc];exact e
  let b := 2048^4*(3^12*z)-3
  have sb : b+3=3^12*(2^44*z) := by unfold b; omega
  have bv : b < v := by omega
  have no : ¬P (6*b+1) := by
    intro g
    apply miss
    rw [show 6*v+1=6*(2187^4*(3^12*z))-17 by omega,
      ← down_chain i 4 (Nat.mul_pos (by decide) h)]
    rwa [show 6*(2048^4*(3^12*z))-17=6*b+1 by omega]
  refine buy_down (w:=w) (k:=0) i early no (by omega)
    (fun r o s => join r o (by omega)) sb ?_ ?_ ?_
  · omega
  · simp
  · simp

/-- A rejected v ≤ w buys the ticket on a purely ternary progression.
No comparison between m and the shifted point is required here. -/
theorem buy_low_40 {P : ℕ → Prop} {m v w u : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*v+1)) (vw : v ≤ w) (wu : w ≤ u) (size : u+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → r < w → P r → P (3*r) → P (6*r+1))
    (deep : 3^40 ∣ v+3) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) := by
  refine buy_down_40 (w:=w) i early miss (by omega)
    (fun r a b => join r a (by omega)) deep (.inl ?_)
  obtain ⟨z,e⟩ := deep
  omega

theorem buy_w_40 {P : ℕ → Prop} {m w u : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*w+1)) (wu : w ≤ u) (size : u+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → r < w → P r → P (3*r) → P (6*r+1))
    (deep : 3^40 ∣ w+3) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) :=
  buy_low_40 i early miss le_rfl wu size join deep

#print axioms buy_down_40
#print axioms buy_low_40
#print axioms buy_w_40
end CollatzConjecture.PairedWindow

/-! Pure ternary conditions for the downward comparison, without a binary hypothesis. -/
namespace CollatzConjecture.PairedWindow

/-- With 42 trits, 15 exchanges of 9 for 8 provide the remaining 44 bits. -/
theorem buy_down_42 {P : ℕ → Prop} {m u w : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*u+1)) (size : u+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → (r < w ∨ (m≤r ∧ r < u)) → P r → P (3*r) → P (6*r+1))
    (deep : 3^42 ∣ u+3)
    (cover : 2048*((u+3)/2187)-3 < w ∨ m ≤ 2048*((u+3)/2187)-3) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) := by
  obtain ⟨z,e⟩ := deep
  have eq : u+3=3^12*(9^15*z) := by rw [←mul_assoc];exact e
  refine buy_down (k:=15) i early miss size join eq cover (dvd_mul_right _ _) ?_
  exact dvd_mul_of_dvd_left (by decide +kernel : (2:ℕ)^44 ∣ 8^15) _

/-- At the high witness, 29 backward cycles put the first step above m. -/
theorem buy_u_203 {P : ℕ → Prop} {m u : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*u+1)) (size : u+3 ≤ 32*m)
    (join : ∀ r, r%2=1 → m≤r → r < u → P r → P (3*r) → P (6*r+1))
    (deep : 3^203 ∣ u+3) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) := by
  refine buy_down_42 (w:=0) i early miss size
    (fun r a b => join r a (by omega) (by omega)) ?_ (.inr (down_cover i early miss deep))
  exact dvd_trans (pow_dvd_pow 3 (by decide : 42 ≤ 203)) deep

#print axioms buy_down_42
#print axioms buy_u_203
end CollatzConjecture.PairedWindow

/-! Shorter ternary prefixes suffice when the first omission is close to u. -/
namespace CollatzConjecture.PairedWindow

/-- At u+3=3⁷E, the shifted join can be paid on one side using any
2^q·512·(E/3^q)−1 in the initial interval with 3^q dividing E. -/
theorem down_seven {P : ℕ → Prop} {m u w E q z : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*u+1))
    (join : ∀ r, r%2=1 → (r < w ∨ (m≤r ∧ r < u)) → P r → P (3*r) → P (6*r+1))
    (eq : u+3=3^7*E) (tri : E=3^q*z) (small : 2^q*(512*z) ≤ m)
    (cover : 2048*E-3 < w ∨ m ≤ 2048*E-3) :
    ¬P (3072*E-5) := by
  have hz : 0 < z := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at tri
    omega
  have ps : P (512*E-1) := by
    rw [tri,mul_left_comm,←shortcutLabel_two_pow_mul_sub_one i]
    have b := Nat.le_mul_of_pos_left (512*z) (Nat.pow_pos (n:=q) (by decide : 0 < (2:ℕ)))
    exact early _ (by omega) (by omega)
  obtain ⟨n,rfl⟩ : ∃ n, E=n+1 := ⟨E-1,by omega⟩
  let t := 2045+2048*n
  have step : P (6*t+1) ↔ P (6*u+1) := by
    rw [show 6*t+1=6*(2048^1*(n+1))-17 by unfold t; omega,
        show 6*u+1=6*(2187^1*(n+1))-17 by omega]
    exact down_chain i 1 (by omega)
  have base : P t ↔ P (767+768*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=3) (u:=256) (c:=1) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have low : P (511+512*n) ↔ P (767+768*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=1) (u:=256) (c:=1) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have triple : P (6135+6144*n) ↔ P (5177+5184*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=5) (u:=192) (c:=3) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have last : P (3067+3072*n) ↔ P (5177+5184*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=4) (u:=192) (c:=3) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  intro paid
  apply miss
  apply step.mp
  apply join t (by unfold t; omega) (by unfold t; omega)
  · rw [base,←low,show 511+512*n=512*(n+1)-1 by omega]
    exact ps
  rw [show 3*t=6135+6144*n by unfold t; omega,triple,←last]
  rwa [show 3067+3072*n=3072*(n+1)-5 by omega]

/-- For q ≤ 4 the same initial-interval test automatically bounds the ticket. -/
theorem buy_seven {P : ℕ → Prop} {m u w E q z k : ℕ}
    (i : ∀ n, P n ↔ P (shortcutStep n)) (early : ∀ y, 0 < y → y < m → P y)
    (miss : ¬P (6*u+1))
    (join : ∀ r, r%2=1 → (r < w ∨ (m≤r ∧ r < u)) → P r → P (3*r) → P (6*r+1))
    (eq : u+3=3^7*E) (tri : E=3^q*z) (small : 2^q*(512*z) ≤ m) (steps : q≤4)
    (cover : 2048*E-3 < w ∨ m ≤ 2048*E-3)
    (nine : 9^k ∣ 3072*E) (bits : 2^63 ∣ 8^k*(3072*E/9^k)) :
    ∃ p, 0 < p ∧ 2^63*p ≤ 32*m ∧ ¬P (2^63*p-5) := by
  have h := down_seven i early miss join eq tri small cover
  have price : 3072*E ≤ 32*m := by
    rcases (show q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  have e : 3072*E-3+3=3072*E := by omega
  apply ticket (u:=3072*E-3) (k:=k) i
  · rwa [show 3072*E-3-2=3072*E-5 by omega]
  · omega
  · rwa [e]
  rwa [e]

#print axioms down_seven
#print axioms buy_seven
end CollatzConjecture.PairedWindow

/-!
# S46. Three paired joins at every positive right index

Each row pays its own start from the initial interval if the join is permitted.
The second premises are ordinary B contacts, with index 3v, 2v, v respectively.
All three conclusions are ordinary contacts with the same C(v).
-/
namespace CollatzConjecture.PairedWindow
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def row₁ (v : ℕ) := 2^55*3^6*v-3
def row₂ (v : ℕ) := 2^44*3^13*v-3
def row₄ (v : ℕ) := 2^22*3^27*v-3

def Row (P : ℕ → Prop) (v r a b : ℕ) : Prop :=
  (r%2=1) ∧
  (P r ↔ P (2^40*a-1)) ∧
  (P (3*r) ↔ P (2^63*b-5)) ∧
  (P (6*r+1) ↔ P (2^67*v-17)) ∧
  (32*(2^40*a) ≤ r+3) ∧
  (2^63*b ≤ 2*(r+3)) ∧
  (0 < a ∧ 0 < b)

theorem Row.odd {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    r%2=1 := h.1

theorem Row.first {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    P r ↔ P (2^40*a-1) := h.2.1

theorem Row.last {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    P (3*r) ↔ P (2^63*b-5) := h.2.2.1

theorem Row.goal {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    P (6*r+1) ↔ P (2^67*v-17) := h.2.2.2.1

theorem Row.small {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    32*(2^40*a) ≤ r+3 := h.2.2.2.2.1

theorem Row.pay {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    2^63*b ≤ 2*(r+3) := h.2.2.2.2.2.1

theorem Row.pos {P : ℕ → Prop} {v r a b : ℕ} (h : Row P v r a b) :
    0 < a ∧ 0 < b := h.2.2.2.2.2.2

variable {P : ℕ → Prop} {m w u c r a b v : ℕ}

theorem row₁_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    Row P v (row₁ v) (2^19*v) (3*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (26264993026824732669+26264993026824732672*n) ↔ P (9849372385059274751+9849372385059274752*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=3) (u:=3283124128353091584) (c:=1) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (576460752303423487+576460752303423488*n) ↔ P (9849372385059274751+9849372385059274752*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=7) (u:=4503599627370496) (c:=7) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (78794979080474198007+78794979080474198016*n) ↔ P (66483263599150104569+66483263599150104576*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=5) (u:=2462343096264818688) (c:=3) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (27670116110564327419+27670116110564327424*n) ↔ P (66483263599150104569+66483263599150104576*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=13) (u:=3377699720527872) (c:=9) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (147573952589676412911+147573952589676412928*n) ↔ P (157589958160948396015+157589958160948396032*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=11) (u:=72057594037927936) (c:=7) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold row₁
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.symm using 2 <;> omega

theorem row₂_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    Row P v (row₂ v) (2^15*v) (2*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (28047626830891450365+28047626830891450368*n) ↔ P (10517860061584293887+10517860061584293888*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=3) (u:=3505953353861431296) (c:=1) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (36028797018963967+36028797018963968*n) ↔ P (10517860061584293887+10517860061584293888*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=14) (u:=2199023255552) (c:=14) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (84142880492674351095+84142880492674351104*n) ↔ P (70995555415693983737+70995555415693983744*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=5) (u:=2629465015396073472) (c:=3) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (18446744073709551611+18446744073709551616*n) ↔ P (70995555415693983737+70995555415693983744*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=25) (u:=549755813888) (c:=17) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (147573952589676412911+147573952589676412928*n) ↔ P (168285760985348702191+168285760985348702208*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=22) (u:=35184372088832) (c:=14) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold row₂
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.symm using 2 <;> omega

theorem row₄_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    Row P v (row₄ v) (2^7*v) (1*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (31984074033670914045+31984074033670914048*n) ↔ P (11994027762626592767+11994027762626592768*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=3) (u:=3998009254208864256) (c:=1) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (140737488355327+140737488355328*n) ↔ P (11994027762626592767+11994027762626592768*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=28) (u:=524288) (c:=28) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (95952222101012742135+95952222101012742144*n) ↔ P (80959687397729501177+80959687397729501184*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=5) (u:=2998506940656648192) (c:=3) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (9223372036854775803+9223372036854775808*n) ↔ P (80959687397729501177+80959687397729501184*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=46) (u:=131072) (c:=31) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (147573952589676412911+147573952589676412928*n) ↔ P (191904444202025484271+191904444202025484288*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=44) (u:=8388608) (c:=28) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold row₄
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.symm using 2 <;> omega

def Gate (m w u c r : ℕ) :=
  r < w ∨ (m ≤ r ∧ (r < u ∨ (Off u r ∧ r < c)))

theorem Row.force (z : Row P v r a b)
    (early : ∀ y, 0 < y → y < m → P y)
    (join : ∀ n, n%2=1 → Gate m w u c n → P n → P (3*n) → P (6*n+1))
    (wu : w ≤ u) (uc : u < c) (size : c+3 ≤ 32*m)
    (miss : ¬P (2^67*v-17)) (g : Gate m w u c r) :
    0 < b ∧ 2^63*b ≤ 64*m ∧ ¬P (2^63*b-5) := by
  have : r < c := by unfold Gate at g; omega
  have hs := z.small
  have ht := z.pay
  have ha := z.pos
  exact ⟨ha.2, by omega, fun p => miss (z.goal.mp (join r z.odd g
    (z.first.mpr (early _ (by omega) (by omega))) (z.last.mpr p)))⟩

private theorem apart_right {x y : ℕ} (lo : x < y) (hi : y < 3*x) :
    Off u x ∨ Off u y := by
  by_contra! h
  unfold Off at h
  obtain ⟨a,ha⟩ := not_forall.mp h.1
  obtain ⟨b,hb⟩ := not_forall.mp h.2
  rw [not_not] at ha hb
  by_cases w : b ≤ a
  · have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) w)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show a+1 ≤ b by omega))
  rw [pow_succ',mul_assoc] at this
  omega

private theorem pair_cut {x y : ℕ} (lo : x < y) (hi : y < 3*x)
    (nx : ¬Gate m w u c x) (ny : ¬Gate m w u c y) (mx : m ≤ x) : c ≤ y := by
  rcases apart_right (u:=u) lo hi with e|e
  · by_contra! q
    exact nx (.inr ⟨mx,.inr ⟨e,by omega⟩⟩)
  · by_contra! q
    exact ny (.inr ⟨by omega,.inr ⟨e,q⟩⟩)

/-- In the unpaid case each rejected right index cuts both possible prices.
Only the three displayed B tests are needed. -/
theorem right_cut (i : ∀ n, P n ↔ P (shortcutStep n))
    (high : 1 < m) (missing : ¬P m) (early : ∀ y, 0 < y → y < m → P y)
    (join : ∀ n, n%2=1 → Gate m w u c n → P n → P (3*n) → P (6*n+1))
    (wu : w ≤ u) (uc : u < c) (o : 0 < v) (miss : ¬P (2^67*v-17))
    (paid : ∀ b, (b=v ∨ b=2*v ∨ b=3*v) → 0 < b → 2^63*b ≤ 64*m → P (2^63*b-5)) :
    w ≤ row₁ v ∧ (m ≤ row₁ v → c ≤ row₂ v) ∧ (m ≤ row₂ v → c ≤ row₄ v) := by
  have cap := window_32 (v:=u) (c:=c) i high missing early
    (fun n od low off lt => join n od (.inr ⟨low,.inr ⟨off,lt⟩⟩))
  have no {x d p : ℕ} (z : Row P v x d p) (k : p=v ∨ p=2*v ∨ p=3*v) :
      ¬Gate m w u c x := by
    intro g
    obtain ⟨h,s,t⟩ := z.force early join wu uc cap miss g
    exact t (paid p k h s)
  have a := no (row₁_ok i o) (by omega)
  have b := no (row₂_ok i o) (by omega)
  have d := no (row₄_ok i o) (by omega)
  refine ⟨le_of_not_gt (fun h => a (.inl h)),pair_cut ?_ ?_ a b,pair_cut ?_ ?_ b d⟩
  all_goals simp only [row₁,row₂,row₄]; omega

#print axioms right_cut

/-- The −35 family interchanges the two positive premises. -/
def SwapRow (P : ℕ → Prop) (v r a b : ℕ) : Prop :=
  (r%2=1) ∧
  (P r ↔ P (2^63*b-5)) ∧
  (P (3*r) ↔ P (2^40*a-1)) ∧
  (P (6*r+1) ↔ P (2^67*v-17)) ∧
  (32*(2^40*a) ≤ r+3) ∧
  (2^63*b ≤ 2*(r+3)) ∧
  (0 < a ∧ 0 < b)

theorem SwapRow.odd {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    r%2=1 := h.1

theorem SwapRow.first {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    P r ↔ P (2^63*b-5) := h.2.1

theorem SwapRow.last {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    P (3*r) ↔ P (2^40*a-1) := h.2.2.1

theorem SwapRow.goal {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    P (6*r+1) ↔ P (2^67*v-17) := h.2.2.2.1

theorem SwapRow.small {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    32*(2^40*a) ≤ r+3 := h.2.2.2.2.1

theorem SwapRow.pay {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    2^63*b ≤ 2*(r+3) := h.2.2.2.2.2.1

theorem SwapRow.pos {P : ℕ → Prop} {v r a b : ℕ} (h : SwapRow P v r a b) :
    0 < a ∧ 0 < b := h.2.2.2.2.2.2

def mirror₀ (v : ℕ) := 2^65*3^2*v-35

theorem mirror₀_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    SwapRow P v (mirror₀ v) (2^19*v) (4*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (332041393326771929053+332041393326771929088*n) ↔ P (52529986053649465339+52529986053649465344*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=9) (u:=648518346341351424) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (36893488147419103227+36893488147419103232*n) ↔ P (52529986053649465339+52529986053649465344*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=9) (u:=72057594037927936) (c:=6) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (996124179980315787159+996124179980315787264*n) ↔ P (9849372385059274751+9849372385059274752*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=13) (u:=121597189939003392) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (576460752303423487+576460752303423488*n) ↔ P (9849372385059274751+9849372385059274752*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=7) (u:=4503599627370496) (c:=7) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (1992248359960631574319+1992248359960631574528*n) ↔ P (168285760985348702191+168285760985348702208*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=21) (u:=949978046398464) (c:=11) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₂ : P (147573952589676412911+147573952589676412928*n) ↔ P (168285760985348702191+168285760985348702208*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=22) (u:=35184372088832) (c:=14) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold mirror₀
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.trans c₂.symm using 2 <;> omega

def mirror₁ (v : ℕ) := 2^54*3^9*v-35

theorem mirror₁_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    SwapRow P v (mirror₁ v) (2^15*v) (3*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (354577405862133891037+354577405862133891072*n) ↔ P (56095253661782900731+56095253661782900736*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=9) (u:=692533995824480256) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (27670116110564327419+27670116110564327424*n) ↔ P (56095253661782900731+56095253661782900736*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=18) (u:=105553116266496) (c:=12) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (1063732217586401673111+1063732217586401673216*n) ↔ P (10517860061584293887+10517860061584293888*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=13) (u:=129850124217090048) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (36028797018963967+36028797018963968*n) ↔ P (10517860061584293887+10517860061584293888*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=14) (u:=2199023255552) (c:=14) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (2127464435172803346223+2127464435172803346432*n) ↔ P (179707499645975396335+179707499645975396352*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=21) (u:=1014454095446016) (c:=11) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₂ : P (147573952589676412911+147573952589676412928*n) ↔ P (179707499645975396335+179707499645975396352*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=33) (u:=17179869184) (c:=21) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold mirror₁
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.trans c₂.symm using 2 <;> omega

def mirror₂ (v : ℕ) := 2^43*3^16*v-35

theorem mirror₂_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    SwapRow P v (mirror₂ v) (2^11*v) (2*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (378642962217034579933+378642962217034579968*n) ↔ P (59902499881991798779+59902499881991798784*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=9) (u:=739537035580145664) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (18446744073709551611+18446744073709551616*n) ↔ P (59902499881991798779+59902499881991798784*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=30) (u:=17179869184) (c:=20) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (1135928886651103739799+1135928886651103739904*n) ↔ P (11231718727873462271+11231718727873462272*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=13) (u:=138663194171277312) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (2251799813685247+2251799813685248*n) ↔ P (11231718727873462271+11231718727873462272*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=21) (u:=1073741824) (c:=21) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (2271857773302207479599+2271857773302207479808*n) ↔ P (191904444202025484271+191904444202025484288*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=21) (u:=1083306204463104) (c:=11) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₂ : P (147573952589676412911+147573952589676412928*n) ↔ P (191904444202025484271+191904444202025484288*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=44) (u:=8388608) (c:=28) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold mirror₂
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.trans c₂.symm using 2 <;> omega

def mirror₄ (v : ℕ) := 2^21*3^30*v-35

theorem mirror₄_ok (i : ∀ n, P n ↔ P (shortcutStep n)) (o : 0 < v) :
    SwapRow P v (mirror₄ v) (2^3*v) (1*v) := by
  obtain ⟨n,rfl⟩ : ∃ n, v=n+1 := ⟨v-1,by omega⟩
  have a₁ : P (431784999454557339613+431784999454557339648*n) ↔ P (68309736241834266619+68309736241834266624*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=9) (u:=843330077059682304) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have a₂ : P (9223372036854775803+9223372036854775808*n) ↔ P (68309736241834266619+68309736241834266624*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=51) (u:=4096) (c:=34) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₁ : P (1295354998363672018839+1295354998363672018944*n) ↔ P (12808075545343924991+12808075545343924992*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=13) (u:=158124389448690432) (c:=4) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have b₂ : P (8796093022207+8796093022208*n) ↔ P (12808075545343924991+12808075545343924992*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=35) (u:=256) (c:=35) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₁ : P (2590709996727344037679+2590709996727344037888*n) ↔ P (218837978263024718401+218837978263024718418*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=21) (u:=1235346792567894) (c:=11) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  have c₂ : P (147573952589676412911+147573952589676412928*n) ↔ P (218837978263024718401+218837978263024718418*n) := by
    refine shortcutLabel_add_mul_of_eq i (k:=66) (u:=2) (c:=42) ?_ ?_ ?_ ?_ n
    all_goals decide +kernel
  unfold mirror₄
  refine ⟨by omega,?_,?_,?_,by omega,by omega,by omega⟩
  · convert a₁.trans a₂.symm using 2 <;> omega
  · convert b₁.trans b₂.symm using 2 <;> omega
  · convert c₁.trans c₂.symm using 2 <;> omega

theorem SwapRow.force (z : SwapRow P v r a b)
    (early : ∀ y, 0 < y → y < m → P y)
    (join : ∀ n, n%2=1 → Gate m w u c n → P n → P (3*n) → P (6*n+1))
    (wu : w ≤ u) (uc : u < c) (size : c+3 ≤ 32*m)
    (miss : ¬P (2^67*v-17)) (g : Gate m w u c r) :
    0 < b ∧ 2^63*b ≤ 64*m ∧ ¬P (2^63*b-5) := by
  have : r < c := by unfold Gate at g; omega
  have hs := z.small
  have ht := z.pay
  have ha := z.pos
  exact ⟨ha.2, by omega, fun p => miss (z.goal.mp (join r z.odd g
    (z.first.mpr p) (z.last.mpr (early _ (by omega) (by omega)))))⟩

/-- A rejected C(v) gives unconditional upper bounds on both high witnesses.
The two joins here always exceed C(v), so the low gap cannot intervene. -/
theorem right_upper (i : ∀ n, P n ↔ P (shortcutStep n))
    (high : 1 < m) (missing : ¬P m) (early : ∀ y, 0 < y → y < m → P y)
    (join : ∀ n, n%2=1 → Gate m w u c n → P n → P (3*n) → P (6*n+1))
    (wu : w ≤ u) (uc : u < c) (o : 0 < v) (miss : ¬P (2^67*v-17))
    (paid : ∀ b, (b=3*v ∨ b=4*v) → 0 < b → 2^63*b ≤ 64*m → P (2^63*b-5)) :
    u ≤ mirror₀ v ∧ c ≤ mirror₁ v := by
  have cap := window_32 (v:=u) (c:=c) i high missing early
    (fun n od low off lt => join n od (.inr ⟨low,.inr ⟨off,lt⟩⟩))
  have no {x d p : ℕ} (z : SwapRow P v x d p) (k : p=3*v ∨ p=4*v) :
      ¬Gate m w u c x := by
    intro g
    obtain ⟨h,s,t⟩ := z.force early join wu uc cap miss g
    exact t (paid p k h s)
  have a := no (mirror₀_ok i o) (by omega)
  have b := no (mirror₁_ok i o) (by omega)
  have l : m ≤ 2^67*v-17 := le_of_not_gt (fun e => miss (early _ (by omega) e))
  have d : m ≤ mirror₀ v := by unfold mirror₀; omega
  refine ⟨le_of_not_gt (fun e => a (.inr ⟨d,.inl e⟩)),pair_cut ?_ ?_ a b d⟩
  all_goals unfold mirror₀ mirror₁; omega

#print axioms right_upper
#print axioms mirror₂_ok
#print axioms mirror₄_ok
end CollatzConjecture.PairedWindow

/-! Ordinary orbit consequence. No site, rank or license for an extra join. -/
namespace CollatzConjecture.PairedWindow
open PairedOrbitCover
set_option maxHeartbeats 1800000

def Failure (q x : ℕ) := x%2=1 ∧ Hit x q ∧ Hit (3*x) q ∧ ¬Hit (6*x+1) q

private theorem follow (y : ℕ) : Stable (fun x => Same x y) := by
  intro x
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i,j+1,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',
      e,Function.iterate_succ_apply']⟩
  rintro ⟨i,j,e⟩
  exact ⟨i+1,j,by rw [Function.iterate_succ_apply,e]⟩

private theorem follow_hit (q : ℕ) : Stable (fun x => Hit x q) := by
  intro x
  constructor
  · rintro (h|⟨p,a,b,h⟩)
    · exact .inl ((follow 1 x).mp h)
    exact .inr ⟨p,a,b,(follow (B p) x).mp h⟩
  rintro (h|⟨p,a,b,h⟩)
  · exact .inl ((follow 1 x).mpr h)
  exact .inr ⟨p,a,b,(follow (B p) x).mpr h⟩

/-- Only five earlier H calls at A(2^j v) are used.  This price bound includes
the minimum right tariff 4608·257·v. -/
theorem seven_failures {v q : ℕ} (o : 0 < v) (rate : 2^19*v < q)
    (sub : ∀ a, (a=2^19*v ∨ a=2^15*v ∨ a=2^11*v ∨ a=2^7*v ∨ a=2^3*v) →
      Hit (A a) (A a/2^40+1))
    (bad : ¬Hit (C v) q) :
    Failure q (row₁ v) ∧ Failure q (row₂ v) ∧ Failure q (row₄ v) ∧
    Failure q (mirror₀ v) ∧ Failure q (mirror₁ v) ∧ Failure q (mirror₂ v) ∧
    Failure q (mirror₄ v) := by
  have entry (a : ℕ)
      (h : a=2^19*v ∨ a=2^15*v ∨ a=2^11*v ∨ a=2^7*v ∨ a=2^3*v) : Hit (A a) q := by
    rcases sub a h with e|⟨p,g,s,t⟩
    · exact .inl e
    exact .inr ⟨p,g,by unfold A at s; omega,t⟩
  have direct (b : ℕ) (h : 0 < b) (l : b < q) : Hit (B b) q :=
    .inr ⟨b,h,l,0,0,rfl⟩
  have plain {x a b : ℕ} (k : Row (fun n => Hit n q) v x a b)
      (s : a=2^19*v ∨ a=2^15*v ∨ a=2^11*v ∨ a=2^7*v ∨ a=2^3*v) (t : b < q) :
      Failure q x :=
    ⟨k.odd,k.first.mpr (entry a s),k.last.mpr (direct _ k.pos.2 t),fun h => bad (k.goal.mp h)⟩
  have swap {x a b : ℕ} (k : SwapRow (fun n => Hit n q) v x a b)
      (s : a=2^19*v ∨ a=2^15*v ∨ a=2^11*v ∨ a=2^7*v ∨ a=2^3*v) (t : b < q) :
      Failure q x :=
    ⟨k.odd,k.first.mpr (direct _ k.pos.2 t),k.last.mpr (entry a s),fun h => bad (k.goal.mp h)⟩
  have i := follow_hit q
  exact ⟨plain (row₁_ok i o) (by omega) (by omega),
    plain (row₂_ok i o) (by omega) (by omega),plain (row₄_ok i o) (by omega) (by omega),
    swap (mirror₀_ok i o) (by omega) (by omega),swap (mirror₁_ok i o) (by omega) (by omega),
    swap (mirror₂_ok i o) (by omega) (by omega),swap (mirror₄_ok i o) (by omega) (by omega)⟩

#print axioms seven_failures
end CollatzConjecture.PairedWindow
