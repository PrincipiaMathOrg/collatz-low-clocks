import Collatz.Community.Ledger.OneFamilySparseTritUnitInverse

namespace CollatzConjecture.OneFamilySparseTritEveryParent
open OneFamilySparseTritUnitInverse (one Bought)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

def buyer (v : ℕ) := 10+144*v

private theorem subdigits (r k t m : ℕ) (hr : r<3^k) (ht : t<3^m) :
    r+3^k*t<3^(k+m) := by
  have le : t+1≤3^m := by omega
  have mul := Nat.mul_le_mul_left (3^k) le
  rw [Nat.mul_add,Nat.mul_one] at mul
  rw [pow_add]; omega

/-- In every raw trit address, both physical rails admit bounded-price positive
senders on one ternary subaddress with all its binary digits free. -/
theorem physical (k r : ℕ) (hr : r<3^k) :
    ∃ R L, k≤L ∧ R<3^L ∧ R%3^k=r ∧
    ∃ hL hU, ∀ t,
      ∃ x y, 0<x ∧ 0<y ∧ 196609*x≤buyer (R+3^L*t) ∧ 196609*y≤buyer (R+3^L*t) ∧
        shortcutStep^[hL] x=buyer (R+3^L*t) ∧ shortcutStep^[hU] y=9*buyer (R+3^L*t)-1 := by
  have hp (i : ℕ) : 0 < 144*3^i := by positivity
  have lowunit : (10+144*r)%3≠0 := by omega
  obtain ⟨s,m,hs,hL,lo⟩ := one (k+2) (10+144*r) 16 (10+144*r) (144*3^k)
    lowunit (by decide) (by omega) (hp k)
  let c := r+3^k*s
  let d := k+m
  have hc : c<3^d := subdigits r k s m hr hs
  have highunit : (89+1296*c)%3≠0 := by omega
  obtain ⟨w,n,hw,hU,hi⟩ := one (d+4) (89+1296*c) 16 (10+144*c) (144*3^d)
    highunit (by decide) (by omega) (hp d)
  let R := c+3^d*w
  let L := d+n
  have hR : R<3^L := subdigits c d w n hc hw
  have rawR : R=r+3^k*(s+3^m*w) := by dsimp [R,d,c]; rw [pow_add]; ring
  refine ⟨R,L,by dsimp [d,L]; omega,hR,?_,hL,hU,fun t => ?_⟩
  · rw [rawR,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · obtain ⟨x,xp,xc,xt⟩ := lo (w+3^n*t)
    obtain ⟨y,yp,yc,yt⟩ := hi t
    have vx : buyer (R+3^L*t) =
        10+144*r+(144*3^k)*(s+3^m*(w+3^n*t)) := by
      dsimp [buyer,R,L,c,d]; simp only [pow_add]; ring
    have vy : buyer (R+3^L*t) = 10+144*c+(144*3^d)*(w+3^n*t) := by
      dsimp [buyer,R,L]; rw [pow_add]; ring
    refine ⟨x,y,xp,yp,vx ▸ xc,vy ▸ yc,?_,?_⟩
    · rw [vx,xt,pow_add]; ring
    · rw [vy,yt,pow_add]
      have eqn (a b : ℕ) : 9*(10+144*a+b)-1=89+1296*a+9*b := by omega
      rw [eqn]; ring

private theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ h x, P x ↔ P (shortcutStep^[h] x)
  | 0,_ => Iff.rfl
  | h+1,x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

theorem original (k r : ℕ) (hr : r<3^k) :
    ∃ R L, k≤L ∧ R<3^L ∧ R%3^k=r ∧
    ∀ t (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith V P (buyer (R+3^L*t)) → Q P (buyer (R+3^L*t)) := by
  obtain ⟨R,L,kl,rp,rr,h,g,anchors⟩ := physical k r hr
  refine ⟨R,L,kl,rp,rr,fun t P inv below => ?_⟩
  obtain ⟨x,y,xp,yp,xc,yc,hx,hy⟩ := anchors t
  have bv : buyer (R+3^L*t) ≤ V (buyer (R+3^L*t)) := by
    unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have xroot := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (xc.trans bv)
  have yroot := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below yp (yc.trans bv)
  have xa := along inv h x
  have ya := along inv g y
  rw [hx] at xa
  rw [hy] at ya
  exact xa.symm.trans (xroot.trans (yroot.symm.trans ya))

#print axioms physical
#print axioms original
end CollatzConjecture.OneFamilySparseTritEveryParent
