import Collatz.Community.Ledger.TriplingChargedClassRank

/-!
The lower arm of the physical (2;1,4) mixed cone at interval price 196609.
For 81*u=1+4*v and v+1=2^(6+2*r)*w, eight fixed ordinary steps
followed by r ordinary O/H pairs give exactly 1+3^r*w. At r=36 this
endpoint is below (2*u)/196609, for every positive, unbounded cofactor.
The only final premise is an interval at the ORIGINAL parent 2*u.
This proves no assertion about convergence of the upper arm v.
The finite-prefix idea is credited to n-8f8701637b; the new contribution
is its exact unbounded cone at the one-family interval price, with a
uniform h>=78 cutoff. Sparse original-Below adapters are in the separate
TriplingOneFamilyMixedLowerArm module.
-/
namespace CollatzConjecture.TriplingOneFamilyMixedLowerArm
open Function
set_option maxHeartbeats 400000
set_option maxRecDepth 10000


private theorem even_step {x y : ℕ} (even : x%2=0) (eqn : x=2*y) :
    shortcutStep x=y := by
  have he : Even x := Nat.even_iff.mpr even
  rw [shortcutStep,ite_eq_left he]
  omega


private theorem odd_step {x y : ℕ} (odd : x%2=1) (eqn : 3*x+1=2*y) :
    shortcutStep x=y := by
  have he : ¬Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega



/-- The fixed O,H,H,O,H,O,O,H prefix, on its entire affine residue class. -/
theorem lower_prefix_affine (j : ℕ) :
    shortcutStep^[8] (237+256*j)=76+81*j := by
  have h1 : shortcutStep (237+256*j)=356+384*j := odd_step (by omega) (by omega)
  have h2 : shortcutStep (356+384*j)=178+192*j := even_step (by omega) (by omega)
  have h3 : shortcutStep (178+192*j)=89+96*j := even_step (by omega) (by omega)
  have h4 : shortcutStep (89+96*j)=134+144*j := odd_step (by omega) (by omega)
  have h5 : shortcutStep (134+144*j)=67+72*j := even_step (by omega) (by omega)
  have h6 : shortcutStep (67+72*j)=101+108*j := odd_step (by omega) (by omega)
  have h7 : shortcutStep (101+108*j)=152+162*j := odd_step (by omega) (by omega)
  have h8 : shortcutStep (152+162*j)=76+81*j := even_step (by omega) (by omega)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (shortcutStep (shortcutStep (shortcutStep (237+256*j))))))))=76+81*j
  rw [h1,h2,h3,h4,h5,h6,h7,h8]

/-- The actual lower prefix has endpoint 1+(v+1)/64, without a division guard. -/
theorem lower_prefix {u v w : ℕ} (shape : 81*u=1+4*v)
    (depth : v+1=64*w) : shortcutStep^[8] u=1+w := by
  have relation : 81*u+3=256*w := by omega
  have residue : u%256=237 := by omega
  have form : u=237+256*(u/256) := by omega
  rw [form,lower_prefix_affine]
  omega


/-- Two actual ordinary steps contract 1+4*z to 1+3*z. -/
theorem cycle_pair (z : ℕ) : shortcutStep^[2] (1+4*z)=1+3*z := by
  have first : shortcutStep (1+4*z)=2+6*z := odd_step (by omega) (by omega)
  have second : shortcutStep (2+6*z)=1+3*z := even_step (by omega) (by omega)
  change shortcutStep (shortcutStep (1+4*z))=1+3*z
  rw [first,second]


/-- The contraction is uniform in both cycle count and unbounded cofactor. -/
theorem cycle_iterate (r w : ℕ) :
    shortcutStep^[2*r] (1+4^r*w)=1+3^r*w := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have start : 1+4^(r+1)*w=1+4*(4^r*w) := by rw [pow_succ]; ring
    rw [show 2*(r+1)=2*r+2 by omega,iterate_add_apply,start,cycle_pair]
    rw [show 1+3*(4^r*w)=1+4^r*(3*w) by ring,ih]
    rw [pow_succ]
    ring


/-- Exact closed form on the full deep binary mixed cone. -/
theorem lower_closed_form {u v : ℕ} (shape : 81*u=1+4*v)
    (r w : ℕ) (depth : v+1=2^(6+2*r)*w) :
    shortcutStep^[8+2*r] u=1+3^r*w := by
  have power : (2:ℕ)^(6+2*r)=64*4^r := by
    rw [pow_add,pow_mul]
    norm_num
  have first := lower_prefix shape (show v+1=64*(4^r*w) by rw [depth,power]; ring)
  rw [Nat.add_comm 8 (2*r),iterate_add_apply,first,cycle_iterate]


/-- Full intercept and slope budget; the +1 endpoint is paid as well. -/
theorem lower_budget {u v w : ℕ} (shape : 81*u=1+4*v)
    (depth : v+1=2^78*w) : 196609*(1+3^36*w)≤2*u := by
  have positive : 0<w := by
    apply Nat.pos_of_ne_zero
    intro zero
    have impossible : v+1=0 := by simpa only [zero,Nat.mul_zero] using depth
    exact Nat.succ_ne_zero v impossible
  norm_num at depth ⊢
  nlinarith only [shape,depth,positive]


/-- Thirty-five cycles do not meet the uniform slope budget by this scheme. -/
theorem cycle35_slope_fails :
    (512:ℕ)*4^35 < 196609*81*3^35 := by decide +kernel


/-- Thirty-six cycles cover the entire 2^78 cone, with no cofactor bound. -/
theorem lower_paid_of_interval {P : ℕ → Prop}
    (hp : ∀ n, P n↔P (shortcutStep n)) {u v : ℕ}
    (shape : 81*u=1+4*v) (depth : 2^78 ∣ v+1)
    (interval : ∀ x : ℕ, 0<x → 196609*x≤2*u → (P x↔P 1)) :
    P u↔P 1 := by
  obtain ⟨w,hw⟩ := depth
  have iterate := lower_closed_form shape 36 w (by simpa using hw)
  have labels : P u↔P (shortcutStep^[80] u) := by
    have any_iterate : ∀ t : ℕ, P u↔P (shortcutStep^[t] u) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
    exact any_iterate 80
  rw [show 8+2*36=80 by decide] at iterate
  rw [iterate] at labels
  exact labels.trans (interval _ (by positivity) (lower_budget shape hw))


/-- The same paid theorem at every binary height h>=78. -/
theorem lower_paid_of_height {P : ℕ → Prop}
    (hp : ∀ n, P n↔P (shortcutStep n)) {u v h : ℕ}
    (shape : 81*u=1+4*v) (height : 78≤h) (depth : 2^h ∣ v+1)
    (interval : ∀ x : ℕ, 0<x → 196609*x≤2*u → (P x↔P 1)) :
    P u↔P 1 :=
  lower_paid_of_interval hp shape ((pow_dvd_pow 2 height).trans depth) interval


/-- Once the lower arm is paid, the remaining comparison is exactly the upper arm. -/
theorem comparison_iff_upper {P : ℕ → Prop}
    (hp : ∀ n, P n↔P (shortcutStep n)) {u v h : ℕ}
    (shape : 81*u=1+4*v) (height : 78≤h) (depth : 2^h ∣ v+1)
    (interval : ∀ x : ℕ, 0<x → 196609*x≤2*u → (P x↔P 1)) :
    (P u↔P v) ↔ (P v↔P 1) := by
  have paid := lower_paid_of_height hp shape height depth interval
  exact ⟨fun h => h.symm.trans paid,fun h => paid.trans h.symm⟩


/-- Explicit closed form at every height h>=78, including all cofactors. -/
theorem lower_closed_form_at_height {u v h : ℕ}
    (shape : 81*u=1+4*v) (height : 78≤h) (w : ℕ)
    (depth : v+1=2^h*w) :
    shortcutStep^[80] u=1+3^36*(2^(h-78)*w) := by
  have exponent : 6+2*36+(h-78)=h := by omega
  have split : (2:ℕ)^h*w=2^(6+2*36)*(2^(h-78)*w) := by
    calc
      (2:ℕ)^h*w = 2^(6+2*36+(h-78))*w := by rw [exponent]
      _ = 2^(6+2*36)*(2^(h-78)*w) := by rw [pow_add]; ring
  simpa only [show 8+2*36=80 by decide] using
    lower_closed_form shape 36 (2^(h-78)*w) (depth.trans split)

#print axioms lower_prefix_affine
#print axioms lower_prefix
#print axioms cycle_pair
#print axioms cycle_iterate
#print axioms lower_closed_form
#print axioms lower_closed_form_at_height
#print axioms lower_budget
#print axioms cycle35_slope_fails
#print axioms lower_paid_of_interval
#print axioms lower_paid_of_height
#print axioms comparison_iff_upper

end CollatzConjecture.TriplingOneFamilyMixedLowerArm
