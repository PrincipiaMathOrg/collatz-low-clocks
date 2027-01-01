import Collatz.Community.Ledger.BoundedActualInversePrefixNow

namespace CollatzConjecture.WeightedCentreCommonUnitPrefixNow
open Function TriplingNineStackedThree BoundedActualInversePrefixNow
set_option maxHeartbeats 4000000

/-- Older even padding preserves ternary units. -/
theorem even_pad_unit (e x : ℕ) (hx : x%3≠0) : (2^e*x)%3≠0 := by
  induction e with
  | zero => simpa using hx
  | succ e ih =>
    rw [pow_succ,show (2:ℕ)^e*2*x=2*(2^e*x) by ring,Nat.mul_mod]
    omega

/-- Common-clock padding of a fixed checked one-odd block. -/
theorem pad_block (ix K x u : ℕ) (hi : 0 < ix) (hK : ix ≤ K)
    (hu : 0<u) (hu3 : u%3≠0) (hbal : 3*u+1=2^ix*x) :
    let X := 2^(K-ix)*u
    0<X ∧ X%3≠0 ∧ shortcutStep^[K] X=x ∧
      3*X+2^(K-ix)=2^K*x := by
  dsimp
  refine ⟨by positivity,even_pad_unit _ _ hu3,?_,?_⟩
  · rw [show K=ix+(K-ix) by omega,iterate_add_apply]
    -- Keep the exponent K-ix in the padding rather than
    -- letting simp expand the original K everywhere.
    have he : ix+(K-ix)-ix=K-ix := by omega
    rw [he,shortcutIterate_two_pow_mul]
    exact inverse_block u x ix hi hbal
  · calc
      _=2^(K-ix)*(3*u+1) := by ring
      _=2^(K-ix)*(2^ix*x) := by rw [hbal]
      _=2^K*x := by rw [←mul_assoc,←pow_add,show K-ix+ix=K by omega]

/-- Two positive unit inputs admit literal one-odd inverse words
on both arms with the SAME clock K in [1,4]. Only the six-unit
one-arm table already checked is used. Padding is after the
inverse odd, hence does not change odd counts or unit status. -/
theorem one_pair (x y : ℕ) (hx : 0<x) (hy : 0<y)
    (hx3 : x%3≠0) (hy3 : y%3≠0) :
    ∃ K ix iy X Y : ℕ, 1 ≤ ix ∧ ix ≤ K ∧ 1 ≤ iy ∧ iy ≤ K ∧ K≤4 ∧
      0<X ∧ 0<Y ∧ X%3≠0 ∧ Y%3≠0 ∧
      shortcutStep^[K] X=x ∧ shortcutStep^[K] Y=y ∧
      3*X+2^(K-ix)=2^K*x ∧ 3*Y+2^(K-iy)=2^K*y := by
  obtain ⟨ix,u,hi,hi4,hu,hu3,hb⟩ := one_inverse x hx hx3
  obtain ⟨iy,v,hj,hj4,hv,hv3,hc⟩ := one_inverse y hy hy3
  let K := max ix iy
  have hKi : ix ≤ K := le_max_left _ _
  have hKj : iy ≤ K := le_max_right _ _
  obtain ⟨hX,hX3,hTx,hBX⟩ := pad_block ix K x u hi hKi hu hu3 hb
  obtain ⟨hY,hY3,hTy,hBY⟩ := pad_block iy K y v hj hKj hv hv3 hc
  exact ⟨K,ix,iy,2^(K-ix)*u,2^(K-iy)*v,hi,hKi,hj,hKj,
    max_le hi4 hj4,hX,hY,hX3,hY3,hTx,hTy,hBX,hBY⟩

/-- Iterated equal-clock unit terms, with explicit p-odd affine
balances. The two arms need NOT have equal individual bit words.
The common length is at most 4p, independently of input size.
This is not a claim of shrink or of an affordable helper. -/
theorem common_prefix (p x y : ℕ) (hx : 0<x) (hy : 0<y)
    (hx3 : x%3≠0) (hy3 : y%3≠0) :
    ∃ K X Y S R : ℕ, p≤K ∧ K≤4*p ∧
      0<X ∧ 0<Y ∧ X%3≠0 ∧ Y%3≠0 ∧
      shortcutStep^[K] X=x ∧ shortcutStep^[K] Y=y ∧
      3^p*X+S=2^K*x ∧ 3^p*Y+R=2^K*y ∧
      (x≠y → X≠Y) := by
  induction p generalizing x y with
  | zero =>
    exact ⟨0,x,y,0,0,by simp,by simp,hx,hy,hx3,hy3,
      by simp,by simp,by simp,by simp,fun h=>h⟩
  | succ p ih =>
    obtain ⟨K,ix,iy,X,Y,hi,hiK,hj,hjK,hK,hX,hY,hX3,hY3,hTx,hTy,hBX,hBY⟩ :=
      one_pair x y hx hy hx3 hy3
    obtain ⟨L,U,V,S,R,hL,hL4,hU,hV,hU3,hV3,hTu,hTv,hBU,hBV,_⟩ :=
      ih X Y hX hY hX3 hY3
    have hT1 : shortcutStep^[K+L] U=x := by rw [iterate_add_apply,hTu,hTx]
    have hT2 : shortcutStep^[K+L] V=y := by rw [iterate_add_apply,hTv,hTy]
    have hB1 : 3^(p+1)*U+(3*S+2^L*2^(K-ix))=2^(K+L)*x := by
      calc
        _=3*(3^p*U+S)+2^L*2^(K-ix) := by rw [pow_succ];ring
        _=2^L*(3*X+2^(K-ix)) := by rw [hBU];ring
        _=_ := by rw [hBX,pow_add];ring
    have hB2 : 3^(p+1)*V+(3*R+2^L*2^(K-iy))=2^(K+L)*y := by
      calc
        _=3*(3^p*V+R)+2^L*2^(K-iy) := by rw [pow_succ];ring
        _=2^L*(3*Y+2^(K-iy)) := by rw [hBV];ring
        _=_ := by rw [hBY,pow_add];ring
    refine ⟨K+L,U,V,3*S+2^L*2^(K-ix),3*R+2^L*2^(K-iy),
      by omega,by omega,hU,hV,hU3,hV3,hT1,hT2,hB1,hB2,?_⟩
    intro h he
    apply h
    rw [←hT1,he,hT2]

#print axioms one_pair
#print axioms common_prefix
end CollatzConjecture.WeightedCentreCommonUnitPrefixNow
