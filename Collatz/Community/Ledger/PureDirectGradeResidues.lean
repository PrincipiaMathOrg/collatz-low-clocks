import Collatz.Community.Ledger.DirectPrefixPackets

namespace CollatzConjecture.PureDirectGradeResidues
open Function TriplingNineStackedThree
open DirectSimultaneousPackets PureTernaryPhaseLift PureDirectArbitraryShrink DirectPrefixPackets

private theorem parent_price (t : ℕ) :
    EvenCoverActualParent.W (parent t)=81000*parent t := by
  have h : MixedBundleHeight.parent t 0=parent t := by
    have aeq : MixedBundleTrajectory.a (MixedBundleHeight.grade t)=812+66*t := by
      change 11*(73+6*t)+9=812+66*t
      ring
    change (2^(MixedBundleTrajectory.a (MixedBundleHeight.grade t))*(1+9*0)-12)=parent t
    rw [aeq] <;> simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] <;> rfl
  have row := MixedBundleHeight.row t 0
  rw [h] at row
  obtain ⟨i,hi⟩ : ∃ i, parent t=HeightThreeNormalForm.source i :=
    ⟨parent t/576,by change parent t=244+576*(parent t/576);omega⟩
  rw [hi,HeightThreeNormalForm.price]

private theorem pow_bound (a : ℕ) : a+1≤(2:ℕ)^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ];omega

private theorem locate {O b t : ℕ} (hb : b+12≤t)
    (hphase : (2:ℕ)^(812+66*t) ≡ b+12 [MOD 3^(O+2)]) :
    ∃ q, parent t=output O b q := by
  let A := (2:ℕ)^(812+66*t)
  let M := (3:ℕ)^(O+2)
  let X := b+12
  have hAX : X≤A := by
    have h := pow_bound (812+66*t)
    dsimp [X,A]
    omega
  have hdiv : X/M≤A/M := Nat.div_le_div_right hAX
  have hmod : A%M=X%M := hphase
  let q := A/M-X/M
  have hqs : A/M=X/M+q := by dsimp [q];omega
  have he : A=X+M*q := calc
    _ = A%M+M*(A/M) := (Nat.mod_add_div _ _).symm
    _ = X%M+M*(X/M+q) := by rw [hmod,hqs]
    _ = (X%M+M*(X/M))+M*q := by ring
    _ = _ := by rw [Nat.mod_add_div]
  have hM : M=9*3^O := by dsimp [M];rw [pow_add];ring
  rw [hM] at he
  refine ⟨q,?_⟩
  change A-12=b+9*3^O*q
  dsimp [X] at he
  omega


/-- The phase at precision 81 is an exact affine function of t. -/
theorem phase81 (t : ℕ) : (2:ℕ)^(812+66*t) ≡ 4+18*t [MOD 81] := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [show 812+66*(t+1)=812+66*t+66 by omega,pow_add]
    have h := ih.mul (show (2:ℕ)^66 ≡ 46 [MOD 81] by decide)
    apply h.trans
    change ((4+18*t)*46)%81=(4+18*(t+1))%81
    rw [show (4+18*t)*46=4+18*(t+1)+81*(2+10*t) by ring,Nat.add_mod]
    have hz : (81*(2+10*t))%81=0 := Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
    rw [hz,Nat.add_zero,Nat.mod_mod]

private theorem bphase {o x b z s : ℕ} (ho : 4≤o)
    (hx : (x+12)%81=(2:ℕ)^(812+66*s)%81)
    (hb : b=x+3^o*z) : (b+12)%81=(4+18*s)%81 := by
  have hh : 3^o=81*3^(o-4) := by
    calc
      _ = 3^(4+(o-4)) := by congr 1;omega
      _ = _ := by rw [pow_add];norm_num
  have h : (3^o*z)%81=0 := Nat.mod_eq_zero_of_dvd ⟨3^(o-4)*z,by rw [hh];ring⟩
  rw [hb,show x+3^o*z+12=x+12+3^o*z by omega,Nat.add_mod,h,Nat.add_zero,Nat.mod_mod,hx]
  exact phase81 s

private theorem phase_mod9 {O b t s : ℕ} (hO : 2≤O) (hs : s<9)
    (hb : (b+12)%81=(4+18*s)%81)
    (ht : (2:ℕ)^(812+66*t) ≡ b+12 [MOD 3^(O+2)]) : t%9=s := by
  have hd : 81 ∣ (3:ℕ)^(O+2) := by
    refine ⟨3^(O-2),?_⟩
    calc
      _ = 3^(4+(O-2)) := by congr 1;omega
      _ = _ := by rw [pow_add];norm_num
  have ht' : (2:ℕ)^(812+66*t) ≡ b+12 [MOD 81] := ht.of_dvd hd
  have ht'' := phase81 t
  change (2:ℕ)^(812+66*t)%81=(b+12)%81 at ht'
  change (2:ℕ)^(812+66*t)%81=(4+18*t)%81 at ht''
  have h : (4+18*t)%81=(4+18*s)%81 := ht''.symm.trans (ht'.trans hb)
  omega

/-- Any packet with the correct phase mod81 gives a cofinal grade
progression in one prescribed mod9 class. -/
theorem packet_progression {H O d c b s : ℕ} (p : Packet H O d c b)
    (hO : 2≤O) (hs : s<9) (hb : (b+12)%81=(4+18*s)%81) :
    ∃ r : ℕ, r%9=s ∧ 9∣3^O ∧ ∀ v : ℕ, ∃ C : ℕ,
      let B := parent (r+3^O*v)
      0<C ∧ 2^d*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[H] C=B ∧
      shortcutStep^[H] (9*C-1)=9*B-1 := by
  have hx : (b+12)%9=4 := by omega
  obtain ⟨t,ht,hphase⟩ := phase_exists O (b+12) hx
  have hts := phase_mod9 hO hs hb hphase
  have hd : 9∣(3:ℕ)^O := by
    refine ⟨3^(O-2),?_⟩
    calc
      _ = 3^(2+(O-2)) := by congr 1;omega
      _ = _ := by rw [pow_add];norm_num
  have hdiv : (3^O*(b+12))%9=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)
  refine ⟨t+3^O*(b+12),?_,hd,?_⟩
  · rw [Nat.add_mod,hts,hdiv,Nat.add_zero,Nat.mod_eq_of_lt hs]
  intro v
  let g := t+3^O*(b+12+v)
  have hg : g=t+3^O*(b+12)+3^O*v := by dsimp [g];ring
  have hhead : b+12≤g := by
    have hpow : 1≤(3:ℕ)^O := by
      have hp : 0<(3:ℕ)^O := by positivity
      omega
    have hm := Nat.mul_le_mul_right (b+12+v) hpow
    dsimp [g]
    omega
  have hph := phase_progression O (b+12) t hphase (b+12+v)
  obtain ⟨q,hq⟩ := locate hhead hph
  let C := input H c q
  have hdon := p.donor q
  have hsh := p.shrink q
  have hct := p.contacts q
  have hpr := parent_price g
  have hsmall : 2^d*C<parent g := hq.symm ▸ hsh
  have hfee : EvenCoverActualParent.W C=81000*C := hdon.2.2
  have hcost : EvenCoverActualParent.W C<EvenCoverActualParent.W (parent g) := by
    rw [hfee,hpr]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    have hp : 1≤(2:ℕ)^d := by
      have hh : 0<(2:ℕ)^d := by positivity
      omega
    have hm := Nat.mul_le_mul_right C hp
    omega
  refine ⟨C,?_⟩
  change 0<C ∧ 2^d*C<parent (t+3^O*(b+12)+3^O*v) ∧ C%9=1 ∧
    EvenCoverActualParent.W C=81000*C ∧
    EvenCoverActualParent.W C<EvenCoverActualParent.W (parent (t+3^O*(b+12)+3^O*v)) ∧
    shortcutStep^[H] C=parent (t+3^O*(b+12)+3^O*v) ∧
    shortcutStep^[H] (9*C-1)=9*parent (t+3^O*(b+12)+3^O*v)-1
  rw [←hg]
  exact ⟨hdon.1,hsmall,hdon.2.1,hfee,hcost,hct.1.trans hq.symm,by rw [hq];exact hct.2⟩

/-- Arbitrary strict shrink in every prescribed grade residue mod9.
The finite prefix loses at most 20 bits, compensated by extra root
atoms. -/
theorem every_mod9 (j s : ℕ) (hs : s<9) :
    ∃ H O r : ℕ, H≤58+29*(j+20)+20 ∧ r%9=s ∧ 9∣3^O ∧
    ∀ v : ℕ, ∃ C : ℕ,
      let B := parent (r+3^O*v)
      0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[H] C=B ∧
      shortcutStep^[H] (9*C-1)=9*B-1 := by
  obtain ⟨h,o,r,x,hh,ho,a,hx⟩ := nine_atoms s hs
  obtain ⟨c,b,p,_⟩ := arbitrary (j+h)
  have p' : Packet (58+29*(j+h)) (39+19*(j+h)) ((3+j)+h) c b := by
    simpa only [Nat.add_assoc] using p
  obtain ⟨c',b',z,p'',hb⟩ := extend p' a
  have hb' := bphase ho hx hb
  obtain ⟨r',hr',hd,hp⟩ := packet_progression p'' (by omega) hs hb'
  exact ⟨_,_,r',by omega,hr',hd,hp⟩

private theorem label {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)


theorem every_mod9_payment (j s : ℕ) (hs : s<9) :
    ∃ O r : ℕ, r%9=s ∧ 9∣3^O ∧
      ∀ v : ℕ, ∀ {P : ℕ → Prop},
      (∀ x,P x ↔ P (shortcutStep x)) →
      let b := parent (r+3^O*v)
      TriplingAgreementBelowWith EvenCoverActualParent.W P b →
        (P b ↔ P (9*b-1)) := by
  obtain ⟨H,O,r,_,hr,hd,hp⟩ := every_mod9 j s hs
  refine ⟨O,r,hr,hd,?_⟩
  intro v P inv
  dsimp only
  intro below
  obtain ⟨C,pos,small,unit,fee,cost,lo,hi⟩ := hp v
  have buy := below C pos unit cost
  have left := label inv H C
  have right := label inv H (9*C-1)
  rw [lo] at left
  rw [hi] at right
  exact left.symm.trans (buy.trans right)

/-- Refine a grade progression at any modulus prime to 3, using
the coprime affine permutation of Fin N. -/
private theorem select_grade (N O r R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 3) :
    ∃ q : ℕ, (r+3^O*q)%N=R%N := by
  let e (i : Fin N) : Fin N := ⟨(3^O*(i:ℕ)+r)%N,Nat.mod_lt _ hN⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq N (3^O*(x:ℕ)+r) (3^O*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime (hc.pow_right O)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2
    (⟨R%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hm : (3^O*(i:ℕ)+r)%N=R%N := congrArg Fin.val he
  exact ⟨i,by rw [add_comm];exact hm⟩

/-- Every grade residue modulo 9N, N prime to 3, contains a cofinal
arithmetic progression with a common-clock strictly cheaper exact-W1
donor of arbitrary prescribed shrink. Congruences mod9 and modN
are stated separately to expose the CRT construction. -/
theorem every_residue (j N R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 3) :
    ∃ H O r : ℕ, H≤58+29*(j+20)+20 ∧ r%9=R%9 ∧ r%N=R%N ∧ 9∣3^O ∧
      ∀ v : ℕ, ∃ C : ℕ,
      let B := parent (r+3^O*N*v)
      0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[H] C=B ∧
      shortcutStep^[H] (9*C-1)=9*B-1 := by
  obtain ⟨H,O,r,hh,hr,hd,hp⟩ := every_mod9 j (R%9) (Nat.mod_lt _ (by decide))
  obtain ⟨q,hq⟩ := select_grade N O r R hN hc
  have hz : (3^O*q)%9=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)
  refine ⟨H,O,r+3^O*q,hh,?_,hq,hd,?_⟩
  · rw [Nat.add_mod,hr,hz,Nat.add_zero,Nat.mod_mod]
  intro v
  dsimp only
  have he : r+3^O*(q+N*v)=r+3^O*q+3^O*N*v := by ring
  rw [←he]
  exact hp (q+N*v)

#print axioms phase81
#print axioms packet_progression
#print axioms every_mod9
#print axioms every_mod9_payment
#print axioms every_residue
end CollatzConjecture.PureDirectGradeResidues
