import Collatz.Community.Ledger.ShortcutBasics

/- A family providing adjacent comparisons at 1 and 2 can compare
   arbitrary multiples of a common cofactor by powers of two and three.
   No enlarged index is required at an intermediate step. -/
namespace CollatzConjecture.AdjacentSmoothTransport
open Function
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 8192

abbrev Near (P : ℕ → Prop) (v : ℕ) : Prop := P (1+v) ↔ P (2+v)
abbrev Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)

inductive Span (m : ℕ) : ℕ → Prop where
  | start : Span m m
  | twice {n : ℕ} : Span m n → Span m (2*n)
  | thrice {n : ℕ} : Span m n → Span m (3*n)

theorem span_iff (m n : ℕ) : Span m n ↔ ∃ i j : ℕ, n = 2^i * 3^j * m := by
  constructor
  · intro z
    induction z with
    | start => exact ⟨0,0,by simp⟩
    | twice _ ih =>
      obtain ⟨i,j,rfl⟩ := ih
      exact ⟨i+1,j,by rw [pow_succ]; ring⟩
    | thrice _ ih =>
      obtain ⟨i,j,rfl⟩ := ih
      exact ⟨i,j+1,by rw [pow_succ]; ring⟩
  · rintro ⟨i,j,rfl⟩
    induction i with
    | zero =>
      simp only [pow_zero,one_mul]
      induction j with
      | zero => simpa using Span.start (m:=m)
      | succ j ih => rw [pow_succ',mul_assoc]; exact ih.thrice
    | succ i ih => rw [pow_succ', mul_assoc 2 (2^i), mul_assoc 2]; exact ih.twice

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem twice (u : ℕ) (h : Near P (2*u)) : P (1+u) ↔ P (1+2*u) := by
  have d := inv (2*(1+u))
  rw [shortcutStep_two_mul,show 2*(1+u)=2+2*u by omega] at d
  exact d.symm.trans h.symm

private theorem thrice (u : ℕ) (h : Near P (2*u)) (g : Near P (3*u)) :
    P (1+u) ↔ P (1+3*u) := by
  have d := inv (2*u+1)
  rw [shortcutStep_two_mul_add_one,add_comm (2*u) 1,add_comm (3*u) 2] at d
  exact (twice inv u h).trans (d.trans g.symm)

/-- Only indices in the same multiplicative class up to the endpoint
    are used. In particular, the intermediate double in a triple fits. -/
theorem connect {K m t H : ℕ}
    (near : ∀ n, Span m n → n ≤ H → Near P (K*n))
    (s : Span m t) (le : t ≤ H) : P (1+K*m) ↔ P (1+K*t) := by
  induction s with
  | start => rfl
  | @twice n a ih =>
    have d := near _ a.twice le
    rw [mul_left_comm K 2] at d ⊢
    exact (ih (by omega)).trans (twice inv _ d)
  | @thrice n a ih =>
    have d := near _ a.twice (by omega)
    have e := near _ a.thrice le
    rw [mul_left_comm K 2] at d
    rw [mul_left_comm K 3] at e ⊢
    exact (ih (by omega)).trans (thrice inv _ d e)

def Contact (K m H x : ℕ) : Prop :=
  ∃ i t : ℕ, Span m t ∧ t ≤ H ∧
    (shortcutStep^[i] x = 1+K*t ∨ shortcutStep^[i] x = 2+K*t)

theorem contact {K m H x : ℕ}
    (near : ∀ n, Span m n → n ≤ H → Near P (K*n))
    (hit : Contact K m H x) : P x ↔ P (1+K*m) := by
  obtain ⟨i,t,s,le,e⟩ := hit
  have d := (connect inv near s le).symm
  rcases e with e|e
  · exact (invariantLabel_of_iterate_eq inv e).trans d
  · exact (invariantLabel_of_iterate_eq inv e).trans ((near t s le).symm.trans d)

/-- The two endpoints may have independent clocks and different phases. -/
theorem compare {K m H x y : ℕ}
    (near : ∀ n, Span m n → n ≤ H → Near P (K*n))
    (left : Contact K m H x) (right : Contact K m H y) : P x ↔ P y :=
  (contact inv near left).trans (contact inv near right).symm

theorem shrink (r w : ℕ) : Near P (4^r*w) ↔ Near P (3^r*w) := by
  have small (a : ℕ) : Near P (4*a) ↔ Near P (3*a) := by
    have x := shortcutLabel_add_two_pow_mul inv 2 1 a
    have y := shortcutLabel_add_two_pow_mul inv 2 2 a
    rw [show shortcutStep^[2] 1 = 1 by decide, show shortcutOddCount 2 1 = 1 by decide] at x
    rw [show shortcutStep^[2] 2 = 2 by decide, show shortcutOddCount 2 2 = 1 by decide] at y
    exact iff_congr x y
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ' 4,pow_succ 3,mul_assoc,mul_assoc,small,mul_left_comm 3]
    exact ih (3*w)

/-- The physical callers at the three gap sizes. -/
def b9 (j : ℕ) := 241426+294912*j
def b7 (j : ℕ) := 57106+73728*j
def b6 (j : ℕ) := 1810+36864*j
def index (t : ℕ) := 54+2^82*t
def donor (t : ℕ) := b9 (index t)
abbrev K : ℕ := 3^48

theorem nine (j : ℕ) : Q P (b9 j) ↔ Near P (48339+59049*j) := by
  have a := shortcutLabel_add_mul_of_eq (k:=15) (r:=241426) (y:=48341) (c:=8)
    (β:=294912) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) j
  have b := shortcutLabel_add_mul_of_eq (k:=15) (r:=2172833) (y:=48340) (c:=6)
    (β:=2654208) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) j
  unfold Q Near b9
  rw [show 9*(241426+294912*j)-1 = 2172833+2654208*j by omega,
    show 1+(48339+59049*j)=48340+59049*j by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega]
  exact (iff_congr a b).trans iff_comm

/-- On this B09 progression the two outputs at the same clock are
    different phases of the positive cycle, with identical slopes. -/
theorem reindex (t : ℕ) : Q P (donor t) ↔ Near P (K*t) := by
  have a := shortcutLabel_add_mul_of_eq (k:=82) (r:=3236986) (y:=1) (c:=38)
    (β:=59049*2^82) (γ:=K) (u:=59049) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=82) (r:=3236987) (y:=2) (c:=38)
    (β:=59049*2^82) (γ:=K) (u:=59049) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  unfold donor index
  refine (nine inv _).trans ?_
  unfold Near
  rw [show 1+(48339+59049*(54+2^82*t))=3236986+59049*2^82*t by omega,
    show 2+(48339+59049*(54+2^82*t))=3236987+59049*2^82*t by omega]
  exact iff_congr a b

/-- Strictly cheaper B09 comparisons suffice at any caller. -/
theorem ranked {W : ℕ → ℕ} {x m H : ℕ}
    (prior : ∀ c, 0<c → c%9=1 → W c < W x → Q P c)
    (cost : ∀ t, Span m t → t ≤ H → W (donor t) < W x)
    (lo : Contact K m H x) (hi : Contact K m H (9*x-1)) : Q P x := by
  apply compare inv _ lo hi
  intro t ht le
  exact (reindex inv t).mp (prior _ (by unfold donor b9; omega)
    (by unfold donor b9; omega) (cost t ht le))

theorem seven {j u : ℕ} (e : 45737+59049*j=2+8*u) :
    Q P (b7 j) ↔ Near P (3*u) := by
  have a := shortcutLabel_add_mul_of_eq (k:=13) (r:=57106) (y:=45740) (c:=8)
    (β:=73728) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) j
  have b := shortcutLabel_add_mul_of_eq (k:=13) (r:=513953) (y:=45737) (c:=6)
    (β:=663552) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) j
  have i := shortcutLabel_add_mul_of_eq (k:=3) (r:=2) (y:=1) (c:=1)
    (β:=8) (γ:=3) (u:=1) inv (by decide) (by decide) (by decide) (by decide) u
  have k := shortcutLabel_add_mul_of_eq (k:=3) (r:=5) (y:=2) (c:=1)
    (β:=8) (γ:=3) (u:=1) inv (by decide) (by decide) (by decide) (by decide) u
  unfold Q b7
  rw [show 9*(57106+73728*j)-1=513953+663552*j by omega, a, b, e,
    show 45740+59049*j=5+8*u by omega, i, k]
  exact iff_comm

theorem six {j u : ℕ} (e : 2900+59049*j=4+16*u) :
    Q P (b6 j) ↔ Near P (3*u) := by
  have a := shortcutLabel_add_mul_of_eq (k:=12) (r:=1810) (y:=2906) (c:=8)
    (β:=36864) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) j
  have b := shortcutLabel_add_mul_of_eq (k:=12) (r:=16289) (y:=2900) (c:=6)
    (β:=331776) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) j
  have i := shortcutLabel_add_mul_of_eq (k:=4) (r:=4) (y:=1) (c:=1)
    (β:=16) (γ:=3) (u:=1) inv (by decide) (by decide) (by decide) (by decide) u
  have k := shortcutLabel_add_mul_of_eq (k:=4) (r:=10) (y:=2) (c:=1)
    (β:=16) (γ:=3) (u:=1) inv (by decide) (by decide) (by decide) (by decide) u
  unfold Q b6
  rw [show 9*(1810+36864*j)-1=16289+331776*j by omega, a, b, e,
    show 2906+59049*j=10+16*u by omega, i, k]
  exact iff_comm

/-- For a gap of one with an offset divisible by eight, the two
    contacts of a direct helper need only one and three clocks. -/
theorem fast (t : ℕ) : Near P (8*t) ↔ Q P (1+4*t) := by
  have h : shortcutStep^[3] (1+8*t) = shortcutStep^[2] (9*(1+4*t)-1) := by
    simp only [iterate_succ_apply,iterate_zero_apply,shortcutStep_eq_ite_mod]
    split_ifs <;> omega
  have g : shortcutStep (2+8*t)=1+4*t := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have a := inv (2+8*t)
  rw [g] at a
  exact (iff_congr (invariantLabel_of_meet inv h) a).trans iff_comm

theorem fast_nine (k : ℕ) :
    Q P (b9 (5+8*k)) ↔ Q P (171793+236196*k) := by
  rw [nine inv,show 48339+59049*(5+8*k)=8*(42948+59049*k) by omega, fast inv]
  rw [show 1+4*(42948+59049*k)=171793+236196*k by omega]

/-- A direct, non-circular compression for the B09 problem considered
    on its own. In this order the threshold on the exponent is 53. -/
theorem earlier {j r w : ℕ} (e : 48339+59049*j=4^(53+r)*w) :
    ∃ i, i<j ∧ (Q P (b9 j) ↔ Q P (b9 i)) := by
  let t := 3^(5+r)*w
  have ht : 0<t := by
    have hw : 0<w := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at e; omega
    unfold t
    positivity
  have hlt : 4^53*t ≤ 4^(53+r)*w*3^5 := by
    have h := Nat.pow_le_pow_left (by decide : 3≤4) r
    unfold t
    rw [pow_add,pow_add]
    calc
      _ ≤ 4^53*(3^5*4^r*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
      _ = _ := by ring
  refine ⟨index t,?_,?_⟩
  · rw [← e] at hlt
    unfold index
    omega
  · rw [nine inv, e, shrink inv]
    have z : 3^(53+r)*w=K*t := by
      unfold K t
      rw [show 53+r=48+(5+r) by omega,pow_add 3 48,mul_assoc]
    rw [z]
    exact (reindex inv t).symm

/-- The number of adjacent-cycle returns can be arbitrary. The test
    is the real cost of the new index, even for nonmonotone weights. -/
theorem via_donor {x r w : ℕ} (identity : Q P x ↔ Near P (4^(48+r)*w))
    {W : ℕ → ℕ} (prior : ∀ c, 0<c → c%9=1 → W c<W x → Q P c)
    (cheap : W (donor (3^r*w)) < W x) : Q P x := by
  rw [identity,shrink inv,pow_add, mul_assoc]
  exact (reindex inv _).mp (prior _ (by unfold donor b9; omega)
    (by unfold donor b9; omega) cheap)

omit inv in
theorem price {r w : ℕ} (pos : 0<w) :
    2^1137 * donor (3^(2752+r)*w) < 4^(2800+r)*w := by
  let z := 3^(2752+r)*w
  have hz : 0<z := by unfold z; positivity
  have cap : donor z ≤ 2^101*z := by
    unfold donor b9 index
    omega
  have saved : 2^1137 * (2^101 * 3^2752) < 4^2800 := by decide +kernel
  calc
    _ ≤ 2^1137 * (2^101*z) := Nat.mul_le_mul_left _ cap
    _ = (2^1137*(2^101*3^2752))*3^r*w := by
      unfold z
      rw [pow_add 3]
      simp only [Nat.mul_assoc]
    _ < 4^2800*3^r*w :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right saved (by positivity)) pos
    _ ≤ 4^(2800+r)*w := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

/-- A single comparison serves three distinct families. We do not
    assume any relation between the labels of smaller numbers. -/
theorem priced {W : ℕ → ℕ} {x r w : ℕ}
    (prior : ∀ c, 0<c → c%9=1 → W c<W x → Q P c)
    (cap : ∀ t, W (donor t) ≤ 2^1137*donor t) (floor : x ≤ W x)
    (pos : 0<w) (size : 4^(2800+r)*w ≤ x)
    (identity : Q P x ↔ Near P (4^(2800+r)*w)) : Q P x := by
  rw [show 2800+r=48+(2752+r) by omega] at identity
  exact via_donor inv (r:=2752+r) (w:=w) identity prior
    ((cap _).trans_lt ((price pos).trans_le (size.trans floor)))

#print axioms connect
#print axioms ranked
#print axioms reindex
#print axioms earlier
#print axioms fast_nine
#print axioms priced
end CollatzConjecture.AdjacentSmoothTransport
