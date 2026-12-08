import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail

namespace CollatzConjecture.TriplingTiedHalfParent
open Function
set_option maxHeartbeats 3000000

private theorem label {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x))
    {h x y : ℕ} (hit : shortcutStep^[h] x=y) : P x ↔ P y := by
  subst y
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private theorem word (a h p b z : ℕ) (endpt : shortcutStep^[h] a=b)
    (slope : shortcutSlope h a=p) : shortcutStep^[h] (a+2^h*z)=b+p*z := by
  rw [shortcutIterate_add_pow,endpt,slope]

private theorem laps (a : ℕ) (ha : a=1 ∨ a=2) (r t : ℕ) :
    shortcutStep^[2*r] (a+4^r*t) = a+3^r*t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1)=2*r+2 by omega,iterate_add_apply,
      show a+4^(r+1)*t=a+2^2*(4^r*t) by rw [pow_succ];ring]
    have two : shortcutStep^[2] a=a := by rcases ha with rfl|rfl <;> decide
    have slope : shortcutSlope 2 a=3 := by rcases ha with rfl|rfl <;> decide
    rw [word a 2 3 a _ two slope,show a+3*(4^r*t)=a+4^r*(3*t) by ring,ih,pow_succ];ring

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {a : ℕ}
    (bin : a%8=2 ∨ a%8=4) (one : a%4782969≠1) (minus : a%4782969≠4782952) : W a≤a := by
  have avoid (m b : ℕ) (hm : 8∣m) (b2 : b%8≠2) (b4 : b%8≠4) : a%m≠b := by
    intro h
    have rem := Nat.mod_mod_of_dvd a hm
    rw [h] at rem
    rcases bin with h|h
    · exact b2 (rem.trans h)
    · exact b4 (rem.trans h)
  have raw : extendedTriplingWeight a=a := by
    simp only [extendedTriplingWeight,ite_eq_right (avoid 8192 2031 (by decide) (by decide) (by decide)),
      ite_eq_right (avoid 16 1 (by decide) (by decide) (by decide)),ite_eq_right one,ite_eq_right minus,
      ite_eq_right (avoid 1099511627776 1099511627759 (by decide) (by decide) (by decide)),
      ite_eq_right (avoid 1099511627776 1099511627768 (by decide) (by decide) (by decide)),
      ite_eq_right (avoid 1099511627776 1099511627775 (by decide) (by decide) (by decide)),
      ite_eq_right (avoid 1099511627776 0 (by decide) (by decide) (by decide)),one_mul]
  have nonone : a%4≠1 := by
    have rem := Nat.mod_mod_of_dvd a (by decide : 4∣8)
    rcases bin with h|h <;> rw [h] at rem <;> exact ne_of_eq_of_ne rem.symm (by decide)
  exact hw.2.2 a raw (Or.inl nonone) (avoid 262144 194543 (by decide) (by decide) (by decide))

/-- The affordable half-parent identifies K+1 with 3K−1 throughout its regular ternary domain. -/
theorem regular {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 3≤j) (admitted : (3+8*4^j*t)%9=1)
    (minus : (2+4*4^j*t)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (3+8*4^j*t)) :
    P ((1+3^(j+1)*t)+1) ↔ P (3*(1+3^(j+1)*t)-1) := by
  obtain ⟨r,hr⟩ : ∃ r,j=r+3 := ⟨j-3,by omega⟩
  subst j
  let v := 4^r*t
  let p := 3^r*t
  let U := 3+512*v
  let K := 1+81*p
  let c := 2+256*v
  have uf : 3+8*4^(r+3)*t=U := by dsimp [U,v]; rw [pow_add];ring
  have kf : 1+3^(r+3+1)*t=K := by dsimp [K,p]; simp only [pow_add];ring
  have cform : 2+4*4^(r+3)*t=c := by dsimp [c,v];rw [pow_add];ring
  rw [uf] at admitted below
  rw [kf]
  rw [cform] at minus
  have rank := (extendedTriplingWeight_ge U).trans (hw.1 U)
  have cf : 2*c=U+1 := by dsimp [c,U];ring
  have cost : W c<W U := by
    by_cases one : c%4782969=1
    · have uone : U%4782969=1 := by clear * - cf one;omega
      have uh : 1048576*U≤extendedTriplingWeight U := by
        simp only [extendedTriplingWeight,uone,ite_true];split_ifs <;>exact le_rfl
      exact (hw.2.1 c).trans_lt ((show 1048576*c<1048576*U by dsimp only [c,U];clear * - v;omega).trans_le (uh.trans (hw.1 U)))
    · exact (light hw (Or.inl (by dsimp only [c];clear * - v;omega)) one minus).trans_lt
        ((show c<U by dsimp only [c,U];clear * - v;omega).trans_le rank)
  have gate := below c (by dsimp only [c];clear * - v;omega) (by clear * - cf admitted;omega) cost
  have cl : shortcutStep^[2*r+8] c=K+1 := by
    rw [iterate_add_apply,show c=2+2^8*v by rfl,word 2 8 81 2 v (by decide) (by decide),
      show 2+81*v=2+4^r*(81*t) by dsimp [v];ring,laps 2 (Or.inr rfl)]
    dsimp [K,p];ring
  have cu : shortcutStep^[2*r+8] (9*c-1)=3*K-1 := by
    rw [iterate_add_apply,show 9*c-1=17+2^8*(9*v) by dsimp only [c];clear * - v;omega,
      word 17 8 27 2 _ (by decide) (by decide),
      show 2+27*(9*v)=2+4^r*(243*t) by dsimp [v];ring,laps 2 (Or.inr rfl)]
    rw [show 3^r*(243*t)=243*p by dsimp [p];ring];dsimp only [K];clear * - p;omega
  exact (label hp cl).symm.trans (gate.trans (label hp cu))

/-- The half-parent gate and its ternary charge repair pay the whole deep odd ray at the original rank. -/
theorem agreement_of_next {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 3≤j) (ht : 0<t) (admitted : (3+8*4^j*t)%9=1)
    (deep : 64∣1+3^(j+1)*t) (next : P ((1+3^(j+1)*t)+1) ↔ P 1)
    (below : TriplingAgreementBelowWith W P (3+8*4^j*t)) :
    P (3+8*4^j*t) ↔ P (9*(3+8*4^j*t)-1) := by
  obtain ⟨r,hr⟩ : ∃ r,j=r+3 := ⟨j-3,by omega⟩
  subst j
  let v := 4^r*t
  let p := 3^r*t
  let U := 3+512*v
  let K := 1+81*p
  let c := 2+256*v
  have uf : 3+8*4^(r+3)*t=U := by dsimp [U,v]; rw [pow_add];ring
  have kf : 1+3^(r+3+1)*t=K := by dsimp [K,p]; simp only [pow_add];ring
  have cform : 2+4*4^(r+3)*t=c := by dsimp [c,v];rw [pow_add];ring
  rw [uf] at admitted below ⊢
  rw [kf] at deep next
  obtain ⟨m,hm⟩ := deep
  have pos : 0<p := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) ht
  have cmp : p≤v := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide) r)
  have rank := (extendedTriplingWeight_ge U).trans (hw.1 U)
  have ord {n : ℕ} (hn : 0<n) (fee : 38*n<U) :=
    TriplingInitialInterval38.initial_interval hp hw below hn (fee.trans_le rank)
  have paidK : P K ↔ P 1 := by
    have l : shortcutStep^[6] K=m := by rw [hm]; exact shortcutFork_halvings 6 m
    exact (label hp l).trans (ord (by clear * - hm;dsimp [K] at hm;omega) (by clear * - hm cmp;dsimp [U]; dsimp [K] at hm;omega))
  obtain ⟨lo,hi,step⟩ := TriplingTiedDepthZeroOddTail.orbits (r+3) t (by clear * - r;omega)
  rw [uf,kf] at lo hi
  rw [kf] at step
  suffices up : P (3*K-1) ↔ P 1 from (label hp lo).trans (paidK.trans (up.symm.trans (label hp hi).symm))
  have cf : 2*c=U+1 := by dsimp [c,U];ring
  by_cases minus : c%4782969=4782952
  · let d := (2*U-2)/9
    have df : 9*d=2*U-2 := by clear * - admitted;dsimp [d]; omega
    have dt : d%531441=531433 := by clear * - cf df minus;omega
    have df2 : 9*d=4+1024*v := by clear * - df;dsimp [U] at df;omega
    have db : d%8=4 := by clear * - df2;omega
    have cost : W d<W U := (light hw (Or.inr db) (by clear * - dt;omega) (by clear * - dt;omega)).trans_lt
      ((show d<U by clear * - df;dsimp [U] at df ⊢;omega).trans_le rank)
    have gate := below d (by clear * - df2;omega) (by clear * - dt;omega) cost
    obtain ⟨z,hz⟩ : ∃ z,d=228+512*z := ⟨d/512,by clear * - df2;omega⟩
    have dl : shortcutStep^[2*r+9] d=1+18*p := by
      rw [iterate_add_apply,hz,show 228+512*z=228+2^9*z by rfl,word 228 9 81 37 z (by decide) (by decide),
        show 37+81*z=1+4^r*(18*t) by rw [show 4^r*(18*t)=18*v by dsimp [v];ring];clear * - hz df2;omega,
        laps 1 (Or.inl rfl)]
      dsimp [p];ring
    have nEq : 9*(1+18*p)=2*K+7 := by dsimp [K];ring
    obtain ⟨l,hl⟩ : ∃ l,1+18*p=15+128*l := ⟨(1+18*p)/128,by clear * - nEq hm;omega⟩
    have dn : shortcutStep^[7] (1+18*p)=1+9*m := by
      rw [hl,show 15+128*l=15+2^7*l by rfl,word 15 7 81 10 l (by decide) (by decide)];clear * - hl hm nEq;omega
    have du : shortcutStep^[2*(r+3)+3] (9*d-1)=2*K-1 := by
      obtain ⟨a,_,_⟩ := TriplingTiedDepthZeroOddTail.orbits (r+3) (2*t) (by clear * - r;omega)
      have twice : 3+8*4^(r+3)*(2*t)=2*(3+8*4^(r+3)*t)-3 := by clear * - r t;rw [show 8*4^(r+3)*(2*t)=2*(8*4^(r+3)*t) by ring];omega
      rw [twice,uf,show 2*U-3=9*d-1 by clear * - df;omega] at a
      rw [a];rw [show 3^(r+3+1)*(2*t)=2*(3^(r+3+1)*t) by ring];clear * - kf;omega
    have upper := hp (2*K-1)
    rw [step] at upper
    exact upper.symm.trans ((label hp du).symm.trans (gate.symm.trans ((label hp dl).trans
      ((label hp dn).trans (ord (by positivity) (by clear * - hm pos cmp;dsimp [U];dsimp [K] at hm;omega))))))
  · have other := regular hp hw (r+3) t (by omega) (by rw [uf];exact admitted) (by rw [cform];exact minus) (by rw [uf];exact below)
    rw [kf] at other
    exact other.symm.trans next

end CollatzConjecture.TriplingTiedHalfParent
#print axioms CollatzConjecture.TriplingTiedHalfParent.regular
#print axioms CollatzConjecture.TriplingTiedHalfParent.agreement_of_next
