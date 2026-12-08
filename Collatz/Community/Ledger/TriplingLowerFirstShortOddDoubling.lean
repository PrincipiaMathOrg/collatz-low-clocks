import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

namespace CollatzConjecture.TriplingLowerFirstShortOddDoubling
open Function TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem avoid {d g M U a b : ℕ} (eq : g+1=4*d) (div : 4*M∣U)
    (rem : (a+1)%(4*M)=4*b) (bad : d%M≠b) : g%U≠a := by
  intro h
  have gm : g ≡ a [MOD U] := by simpa only [h] using (Nat.mod_modEq g U).symm
  have e : 4*(d%M)=4*b := (Nat.mul_mod_mul_left 4 d M).symm.trans <|
    (show (4*d)%(4*M)=(a+1)%(4*M) by rw [←eq];exact (gm.of_dvd div).add_right 1).trans rem
  exact bad (by clear * -e;omega)

private theorem regularWeight {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {d g : ℕ} (eq : g+1=4*d) (tri : d%81=68) (one : d%1024≠508)
    (zero : ¬16384∣d) (minus : ¬16384∣d+4) : W g≤g := by
  have tr : g%81=28 := by
    have e:=Nat.mod_add_div d 81;rw [tri] at e;clear * -e eq;omega
  have e : g%4=3 := by clear * -eq;omega
  have two (M a : ℕ) (dv : 4∣M) (ex : a%4≠3) : g%M≠a := by
    intro h;apply ex;rw [←h,Nat.mod_mod_of_dvd _ dv,e]
  have three (a : ℕ) (ex : a%81≠28) : g%4782969≠a := by
    intro h;apply ex;rw [←h,Nat.mod_mod_of_dvd _ (by decide : 81∣4782969),tr]
  have n0 : d%16384≠0 := fun h=>zero (Nat.dvd_of_mod_eq_zero h)
  have n4 : d%16384≠16380 := by
    intro h;apply minus
    exact ⟨d/16384+1,by have t:=Nat.mod_add_div d 16384;rw [h] at t;clear * -t;omega⟩
  have a1 := avoid (U:=8192) (a:=2031) eq (by decide) (by decide) one
  have a2 := avoid (U:=262144) (a:=194543) eq (by decide) (by decide) one
  have a3 := avoid (U:=1099511627776) (a:=1099511627775) eq (by decide) (by decide) n0
  have a4 := avoid (U:=1099511627776) (a:=1099511627759) eq (by decide) (by decide) n4
  apply hw.2.2 _ _ (Or.inl (by clear * -e;omega)) a2
  simp only [extendedTriplingWeight,a1,a3,a4,three 1 (by decide),three 4782952 (by decide),
    two 16 1 (by decide) (by decide),two 1099511627776 0 (by decide) (by decide),
    two 1099511627776 1099511627768 (by decide) (by decide),ite_false,one_mul]

private theorem lowArm {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (dz : 8*d=3*c+1) (tri : d%81=68)
    (below : TriplingAgreementBelowWith W P B) : P (9*d-1)↔P 1 := by
  let s:=d/81
  have de : d=68+81*s := by rw [←tri];exact (Nat.mod_add_div _ _).symm
  have ce : c=181+216*s := by linarith only [de,dz]
  let r:=241+288*s
  let w:=5789+6912*s
  let m:=16056653331157025890862+26588814358957503287787*k
  have inner : 3^29*v=1+4*m := by rw [physical];dsimp only [m];ring
  have second : 9*m=1+4*w := by dsimp only [w];linarith only [inner,cv,ce]
  have hard : w+1=6*(1+4*r) := by dsimp only [w,r];ring
  have last : r%4=1 := by dsimp only [r];clear * -s;omega
  have funded:=((TriplingLowerFirstShortCofactor.residual hp hw physical parent inner second hard below).2 last).2.2.1
  have ca : (3*r+1)/4=c := by dsimp only [r];rw [ce];clear * -s;omega
  rw [ca] at funded
  have hit:=link hp (723,864) (611,729) 5 0 (by decide +kernel) s
  change (P (723+864*s)↔P (611+729*s)) at hit
  rw [show 4*c-1=723+864*s by rw [ce];clear * -s;omega] at funded
  rw [show 9*d-1=611+729*s by rw [de];clear * -s;omega]
  exact hit.symm.trans funded

/-- The lower member of the signed doubling pair on all odd p=0 gaps.
All fees use the original parent; the four charges on the ordinary gate are
covered by two signed returns and a common crest. -/
theorem lower {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (dz : 8*d=3*c+1)
    (below : TriplingAgreementBelowWith W P B) : P (16*d-5)↔P 1 := by
  have dv : 4096*d=3^32*v+617 := by linarith only [cv,dz]
  have tri : d ≡ 68 [MOD 81] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 81 4096)
    change (4096*d)%81=4096*68%81
    rw [dv,Nat.add_mod,Nat.mul_mod];norm_num
  change d%81=68 at tri
  have vp : 0<v := by rw [physical];positivity
  have dp : 0<d := by clear * -dz;omega
  have fee : 61*d<B := by linarith only [dv,parent,physical,Nat.zero_le k]
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have interval {n : ℕ} (pos : 0<n) (cost : 38*n<B) : P n↔P 1 :=
    TriplingInitialInterval38.initial_interval hp hw below pos (cost.trans_le rank)
  by_cases one : d%1024=508
  · have dt : d ≡ 1532 [MOD 3072] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 1024)).mp
        ⟨((show d ≡ 68 [MOD 81] from tri).of_dvd (by decide : 3∣81)).trans (by decide : 68 ≡ 1532 [MOD 3]),one⟩
    let n:=d/3072
    have de : d=1532+3072*n := by change d%3072=1532 at dt;rw [←dt];exact (Nat.mod_add_div _ _).symm
    have gg : 3^31*v-1=2091484+4194304*n := by apply Nat.sub_eq_of_eq_add;linarith only [dv,de]
    have pay:=interval (show 0<2^31*v-1 by clear * -vp;omega)
      ((Nat.mul_le_mul_left 38 (Nat.sub_le (2^31*v) 1)).trans_lt (by linarith only [parent,vp]))
    have grade:=(label hp (adaptive_odd_shift 31 v vp)).symm.trans pay
    rw [gg] at grade
    rw [show 16*d-5=24507+49152*n by rw [de];clear * -n;omega]
    exact (link hp (24507,49152) (2091484,4194304) 14 22 (by decide +kernel) n).trans grade
  by_cases zero : 16384∣d
  · obtain ⟨i,iD⟩:=zero
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by clear * -iD dp;omega)
    have de : d=16384+16384*n := by clear * -iD;omega
    let g:=48*d-14
    have ge : g=786418+786432*n := by dsimp only [g];rw [de];clear * -n;omega
    have gr : g ≡ 10 [MOD 648] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 81)).mp
        ⟨(by change g%8=2;rw [ge];clear * -n;omega),(by change g%81=10;dsimp only [g];have h:=Nat.mod_add_div d 81;rw [tri] at h;clear * -h;omega)⟩
    have gl : W g≤g := by
      have raw : g=10+648*(g/648) := by change g%648=10 at gr;rw [←gr];exact (Nat.mod_add_div _ _).symm
      conv_lhs => rw [raw]
      exact (light_sound hw (c:=(10,648)) (by decide) (g/648)).trans_eq raw.symm
    have gate:=below g (by rw [ge];positivity) ((gr.of_dvd (by decide : 9∣648)) : g%9=1)
      (gl.trans_lt ((show g<B by dsimp only [g];clear * -fee;omega).trans_le rank))
    have pay:=interval (show 0<26243+26244*n by positivity)
      (by clear * -fee de;omega)
    rw [show 9*g-1=7077761+7077888*n by rw [ge];clear * -n;omega,ge] at gate
    rw [show 16*d-5=262139+262144*n by rw [de];clear * -n;omega]
    exact (link hp (262139,262144) (786418,786432) 1 1 (by decide +kernel) n).trans
      (gate.trans ((link hp (7077761,7077888) (26243,26244) 18 2 (by decide +kernel) n).trans pay))
  by_cases minus : 16384∣d+4
  · obtain ⟨i,iD⟩:=minus
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by clear * -iD;omega)
    have de : d=16380+16384*n := by clear * -iD;omega
    have pay:=interval (show 0<19682+19683*n by positivity) (by clear * -fee de;omega)
    rw [show 16*d-5=262075+262144*n by rw [de];clear * -n;omega]
    exact (link hp (262075,262144) (19682,19683) 18 0 (by decide +kernel) n).trans pay
  let g:=4*d-1
  have ge : g+1=4*d := by dsimp only [g];clear * -dp;omega
  have light:=regularWeight hw ge tri one zero minus
  have adm : g%9=1 := by have h:=Nat.mod_add_div d 81;rw [tri] at h;clear * -ge h;omega
  have gate:=below g (by clear * -ge dp;omega) adm
    (light.trans_lt ((show g<B by clear * -ge fee;omega).trans_le rank))
  have prior := lowArm hp hw physical parent cv dz tri below
  obtain ⟨n,dn⟩:=Nat.exists_eq_succ_of_ne_zero dp.ne'
  rw [show g=3+4*n by clear * -ge dn;omega,
    show 9*(3+4*n)-1=26+36*n by clear * -n;omega] at gate
  rw [show 9*d-1=8+9*n by rw [dn];clear * -n;omega] at prior
  rw [show 16*d-5=11+16*n by rw [dn];clear * -n;omega]
  exact (link hp (11,16) (26,36) 3 1 (by decide +kernel) n).trans
    (gate.symm.trans ((link hp (3,4) (8,9) 2 0 (by decide +kernel) n).trans prior))

#print axioms lower
end CollatzConjecture.TriplingLowerFirstShortOddDoubling
