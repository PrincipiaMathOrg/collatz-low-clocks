import Collatz.Ledger.GapTwoDyadicAdaptive

/-! Occupied cofactor classes for the height-forty lower-first return. -/

namespace CollatzConjecture.TriplingLowerFirstTiedOccupancy

private abbrev base : ℕ := 48169959993471077672587

private theorem liftCRT (A d M S t r L : ℕ) (dpos : 0<d) (mpos : 0<M)
    (apos : 0<A) (co : d.Coprime M) (it : A*t ≡ S [MOD M]) :
    ∃ u k : ℕ, L<u ∧ L<k ∧ u ≡ r [MOD d] ∧ A*u=S+M*k := by
  obtain ⟨y,yd,yt⟩:=Nat.chineseRemainder co r t
  let bound:=S+M*(L+1)
  let shift:=(d*M)*bound
  let u:=y+shift
  have zd : shift ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨M*bound,by dsimp only [shift];ring⟩
  have zt : shift ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨d*bound,by dsimp only [shift];ring⟩
  have ur : u ≡ r [MOD d] := by simpa only [u,Nat.add_zero] using yd.add zd
  have ut : u ≡ t [MOD M] := by simpa only [u,Nat.add_zero] using yt.add zt
  have grow : bound≤u := (Nat.le_mul_of_pos_left bound (Nat.mul_pos dpos mpos)).trans (Nat.le_add_left shift y)
  clear_value u
  have gr : u≤A*u:=Nat.le_mul_of_pos_left u apos
  have hi := grow.trans gr
  have lo : S≤A*u := (Nat.le_add_right S _).trans hi
  obtain ⟨k,eq⟩:= (Nat.modEq_iff_exists_eq_add lo).mp ((ut.mul_left A).trans it).symm
  refine ⟨u,k,?_,?_,ur,eq⟩
  · exact ((Nat.le_mul_of_pos_left (L+1) mpos).trans (Nat.le_add_left _ S)).trans grow
  · change S+M*(L+1)≤A*u at hi
    rw [eq] at hi
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hi) mpos

private theorem realization (h p r L : ℕ) :
    ∃ u k : ℕ, L<u ∧ L<k ∧ u ≡ r [MOD 2^p] ∧ 2^(h+3)*u=base+3^48*k := by
  let inv : ℕ := 39883221538436254931681
  have hi : 2*inv ≡ 1 [MOD 3^48] := by decide
  have hp := (hi.pow (h+3)).mul_right base
  rw [mul_pow,one_pow,one_mul,Nat.mul_assoc] at hp
  exact liftCRT _ _ _ _ _ r L (by positivity) (by positivity) (by positivity)
    (Nat.Coprime.pow p 48 (by decide : Nat.Coprime 2 3)) hp

/-- Every odd dyadic cofactor class occurs arbitrarily far out on the physical
height-forty row, with its specified signed phase. -/
theorem occupied (h p r L : ℕ) (hp : 2≤p) (hr : Odd r) :
    ∃ u k v m w B : ℕ, L<u ∧ L<k ∧ Odd u ∧ u ≡ r [MOD 2^p] ∧
      v=935833603+1549681956*k ∧ 2048*(2^40*v)=81*B+509 ∧
      3^29*v=1+4*m ∧ 9*m=1+4*w ∧ w+1=3*(2^(h+1)*u) ∧
      ((3^h*r)%4=1 → (3^((h+1)+1)*u)%4=1) := by
  obtain ⟨u,k,ul,kl,ur,hit⟩:=realization h p r L
  let v:=935833603+1549681956*k
  let B:=26016172010812275849235+43081154812249267765248*k
  let m:=16056653331157025890862+26588814358957503287787*k
  let X:=2^(h+1)*u
  let w:=3*X-1
  have um : u ≡ r [MOD 4] := ur.of_dvd (Nat.pow_dvd_pow 2 hp)
  have u2 : u ≡ r [MOD 2] := um.of_dvd (by decide)
  change u%2=r%2 at u2
  have uo : Odd u := Nat.odd_iff.mpr (u2.trans (Nat.odd_iff.mp hr))
  have vq : 3^29*v=1+4*m := by dsimp only [v,m];ring
  have up : 0<u := uo.pos
  have xp : 0<X := by dsimp only [X];positivity
  have wx : w+1=3*X := Nat.sub_add_cancel (Nat.mul_pos (by decide : 0<3) xp)
  have xq : 4*X=base+3^48*k := by
    rw [←hit,pow_add (2:ℕ) (h+1) 2];dsimp only [X];ring
  refine ⟨u,k,v,m,w,B,ul,kl,uo,ur,rfl,?_,vq,?_,wx,?_⟩
  · dsimp only [v,B];ring
  · dsimp only [base,m] at xq ⊢
    clear * -wx xq
    linarith only [wx,xq]
  · intro phase
    have hf : 3^h*u ≡ 1 [MOD 4] := (um.mul_left (3^h)).trans phase
    have md : (3^h*u)%4=1 := hf
    rw [show 3^((h+1)+1)*u=9*(3^h*u) by rw [pow_add (3:ℕ) h 2];ring,
      Nat.mul_mod,md]

end CollatzConjecture.TriplingLowerFirstTiedOccupancy
#print axioms CollatzConjecture.TriplingLowerFirstTiedOccupancy.occupied
