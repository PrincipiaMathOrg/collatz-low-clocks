import Collatz.Community.Ledger.WalletAffineTrail
import Collatz.Community.Ledger.WalletClockPaddingCore
namespace CollatzConjecture.WalletAffineUnitChain
open AffineMergeChecker WalletAffineTrail
local notation "T" => shortcutStep

private theorem next_div {f : Aff} {n : ℕ} (div : 2^(n+1)∣f.s) :
    f.s%2=0 ∧ 2^n∣f.step.s :=by
  obtain ⟨t,eq⟩:=div;rw [pow_succ'] at eq
  refine ⟨by rw [eq,Nat.mul_assoc];omega,?_⟩
  unfold Aff.step
  split <;> dsimp only <;> rw [eq]
  · exact ⟨t,by rw [Nat.mul_assoc];omega⟩
  · refine ⟨3*t,?_⟩;rw [show 3*(2*2^n*t)=2*(2^n*(3*t)) by ring];omega

theorem eval_steps (f : Aff) (k : ℕ) (div : 2^k∣f.s) (t : ℕ) :
    (Aff.step^[k] f).eval t=T^[k] (f.eval t) :=by
  induction k generalizing f with
  | zero=>rfl
  | succ k ih=>
    obtain ⟨ev,rest⟩:=next_div div
    rw [Function.iterate_succ_apply,ih _ rest,←Aff.eval_step f ev,Function.iterate_succ_apply]

private theorem ext_point (f g : Aff) (eq : ∀ t,f.eval t=g.eval t) : f=g :=by
  obtain ⟨a,s⟩:=f;obtain ⟨b,r⟩:=g
  have zero:=eq 0;have one:=eq 1
  simp only [Aff.eval,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at zero one
  congr <;> omega

theorem force (H : List Aff) (f g : Aff) (k : ℕ) (div : 2^k∣f.s)
    (ends : ∀ t,T^[k] (f.eval t)=g.eval t) : Trail H f g :=by
  have eq:=ext_point _ g (fun t=>(eval_steps f k div t).trans (ends t))
  exact eq ▸ steps H f k div

theorem terminal (a h j v t : ℕ) (one : T^[h] a=1) :
    T^[2*j+h] (a+2^h*(2^(2*j)*v*t))=1+3^j*shortcutSlope h a*v*t :=by
  rw [Function.iterate_add_apply,shortcutIterate_add_pow,one,
    show shortcutSlope h a*(2^(2*j)*v*t)=2^(2*j)*(shortcutSlope h a*v*t) by ring,
    WalletClockPaddingCore.repeat2 1 (Or.inl rfl)]
  ring

theorem seed (H : List Aff) (f g : Aff) (h j v : ℕ)
    (hit : T^[h] f.a=1) (fs : f.s=2^h*(2^(2*j)*v))
    (ga : g.a=1) (gs : g.s=3^j*shortcutSlope h f.a*v) : Trail H f g :=by
  apply force _ _ _ (2*j+h)
  · rw [fs,pow_add];exact ⟨v,by ring⟩
  · intro t;unfold Aff.eval;rw [fs,ga,gs,Nat.mul_assoc (2^h)]
    simpa only [Nat.mul_assoc] using terminal f.a h j v t hit

def unit (s : ℕ) : Aff :=⟨1,s⟩
def menu (s : ℕ→ℕ) (d : ℕ) :=(List.range d).map (fun i=>unit (s i))

theorem bridge (s : ℕ→ℕ) (d : ℕ) (rate : ∀ i,i<d → 9*s i=8*s (i+1)) :
    Trail (menu s d) (unit (s 0)) (unit (s d)) :=by
  have path (i : ℕ) (le : i≤d) : Trail (menu s d) (unit (s 0)) (unit (s i)) :=by
    induction i with
    | zero=>exact .refl _
    | succ i ih=>
      have lt : i<d :=by omega
      have hi : i<(menu s d).length :=by simpa [menu] using lt
      apply append (ih (by omega))
      apply Trail.pay i hi
      · rw [List.getD_eq_getElem _ _ hi]
        simp [menu]
      · change 1≤1;decide
      apply force _ _ _ 3
      · change 8∣9*s i;exact ⟨_,rate i lt⟩
      · intro t
        change T^[3] (8+(9*s i)*t)=1+s (i+1)*t
        rw [rate i lt,Nat.mul_assoc,show (8:ℕ)=2^3 by decide,shortcutIterate_add_pow,
          show T^[3] (2^3)=1 by decide,show shortcutSlope 3 (2^3)=1 by decide,one_mul]
  exact path _ le_rfl

#print axioms force
#print axioms bridge
end CollatzConjecture.WalletAffineUnitChain
