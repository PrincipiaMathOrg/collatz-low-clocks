import Collatz.Community.Ledger.WalletFixedReleasePorts
namespace CollatzConjecture.WalletMixedPhaseRealization
open WalletWholeCalledExit (Y)
private theorem crt {c m : ℕ} (cop : c.Coprime m) (a b bound : ℕ)
    (positive : 0<c*m) :
    ∃ y≥bound, y≡a [MOD c] ∧ y≡b [MOD m] :=by
  obtain ⟨base,hc,hm⟩:=Nat.chineseRemainder cop a b
  let y:=base+(c*m)*bound
  have large : bound≤y:=(Nat.le_mul_of_pos_left _ positive).trans (Nat.le_add_left _ _)
  have both:base≡y [MOD c*m]:=(Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr ⟨bound,rfl⟩
  exact ⟨y,large,(both.of_dvd (dvd_mul_right _ _)).symm.trans hc,
    (both.of_dvd (dvd_mul_left _ _)).symm.trans hm⟩

theorem affine {c m : ℕ} (cop : c.Coprime m) (a b : ℕ) (positive : 0<c*m) :
    ∃ x, a+c*x ≡ b [MOD m] :=by
  obtain ⟨y,hy,ha,hb⟩:=crt cop a b a positive
  obtain ⟨x,eq⟩:=(Nat.modEq_iff_exists_eq_add hy).mp ha.symm
  exact ⟨x,eq ▸ hb⟩

private theorem cop (p q : ℕ) : Nat.Coprime (3^p) (2^q) :=
    ((by decide : Nat.Coprime 3 2).pow_left p).pow_right q

theorem physical (K bits V0 trits centre bound : ℕ) :
    ∃ v≥bound, v≡centre [MOD 3^trits] ∧ ∃ U V, Y v+112=2^199*U ∧
      3^130*U=5+2^K*V ∧ V≡V0 [MOD 2^bits] :=by
  let a:=3^130*(2416530168341+112)
  let b:=2^199*(5+2^K*V0)
  let m:=199+K+bits
  obtain ⟨x,hx⟩:=affine (cop 156 m) a b (by positivity)
  obtain ⟨v,hi,three,two⟩:=crt (cop trits m) centre x (bound+b) (by positivity)
  have hv : a+3^156*v ≡ b [MOD 2^m] := ((Nat.ModEq.refl a).add (two.mul_left (3^156))).trans hx
  have big : b≤a+3^156*v := by
    have vge:=Nat.le_mul_of_pos_left v (by positivity : 0<(3:ℕ)^156)
    omega
  obtain ⟨k,eq⟩:=(Nat.modEq_iff_exists_eq_add big).mp hv.symm
  let V:=V0+2^bits*k
  have line : 3^130*(Y v+112)=2^199*(5+2^K*V) :=by
    have af : 3^130*(Y v+112)=a+3^156*v:=by unfold a Y;ring
    rw [af,eq]
    dsimp only [b,m,V]
    rw [pow_add,pow_add];ring
  have div : 2^199∣3^130*(Y v+112):=⟨_,line⟩
  obtain ⟨U,head⟩:=(cop 130 199).symm.dvd_of_dvd_mul_left div
  have shell : 3^130*U = 5+2^K*V:=by
    rw [head,show 3^130*(2^199*U)=2^199*(3^130*U) by ring] at line
    exact Nat.eq_of_mul_eq_mul_left (by positivity) line
  refine ⟨v,(Nat.le_add_right bound b).trans hi,three,U,V,head,shell,?_⟩
  exact ((Nat.modEq_iff_exists_eq_add (Nat.le_add_right V0 _)).mpr ⟨k,rfl⟩).symm

#print axioms physical
end CollatzConjecture.WalletMixedPhaseRealization
