import Collatz.Community.Ledger.DirectCofinalPackets
import Collatz.Community.Ledger.PureTernaryPhaseUniqueness

namespace CollatzConjecture.PureDirectPrefixPolicy
open Function DirectSimultaneousPackets PureTernaryPhaseLift PureDirectArbitraryShrink
open DirectPrefixPackets DirectCofinalPackets PureDirectGradeResidues PureTernaryPhaseUniqueness

set_option maxRecDepth 2000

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



private theorem pow_dvd {m n : ℕ} (hm : m≤n) : (3:ℕ)^m ∣ 3^n := by
  refine ⟨3^(n-m),?_⟩
  rw [←pow_add]
  congr 1
  omega

/-- A paired exact-fee packet with a compatible phase gives a cofinal
progression in any prescribed ternary grade residue, at arbitrary depth. -/
theorem packet_progression_at {H O d c b m s : ℕ} (p : Packet H O d c b)
    (hm : m≤O) (hs : s<3^m) (hx : (b+12)%9=4)
    (hb : (2:ℕ)^(812+66*s) ≡ b+12 [MOD 3^(m+2)]) :
    ∃ r : ℕ, r%3^m=s ∧ 3^m∣3^O ∧
    ∀ v : ℕ, ∃ C : ℕ,
      let B := parent (r+3^O*v)
      0<C ∧ 2^d*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[H] C=B ∧
      shortcutStep^[H] (9*C-1)=9*B-1 := by
  obtain ⟨t,ht,hts,hphase⟩ := prescribed_lift m O s (b+12) hm hs hx hb
  have hd := pow_dvd hm
  have hdiv : (3^O*(b+12))%3^m=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)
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


/-- A single certified atom with a compatible phase at any finite
depth can be appended to the published root-terminal packet. The
strict aggregate slope determines achievable shrink, and the
output progression remains in the prescribed grade class. -/
theorem atom_progression_at {h o r x m s n d : ℕ} (a : Atom h o r x)
    (hm : m+2≤o) (hs : s<3^m)
    (hx : (x+12)%9=4)
    (hphase : (2:ℕ)^(812+66*s) ≡ x+12 [MOD 3^(m+2)])
    (slope : (2:ℕ)^(d+(58+29*n+h))<3^(39+19*n+o)) :
    ∃ r' : ℕ, r'%3^m=s ∧ 3^m∣3^(39+19*n+o) ∧
      ∀ v : ℕ, ∃ C : ℕ,
        let B := parent (r'+3^(39+19*n+o)*v)
        0<C ∧ 2^d*C<B ∧ C%9=1 ∧
        EvenCoverActualParent.W C=81000*C ∧
        EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
        shortcutStep^[58+29*n+h] C=B ∧
        shortcutStep^[58+29*n+h] (9*C-1)=9*B-1 := by
  obtain ⟨c,b,p,_⟩ := arbitrary n
  obtain ⟨c',b',z,p',hb⟩ := extend_cofinal p a slope
  have hp := pow_dvd hm
  have hz : (3^o*z)%3^(m+2)=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hp _)
  have hphase' : b'+12 ≡ x+12 [MOD 3^(m+2)] := by
    change (b'+12)%3^(m+2)=(x+12)%3^(m+2)
    rw [hb,show x+3^o*z+12=x+12+3^o*z by omega,Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]
  have h2 : (2 : ℕ) ≤ m + 2 := by omega
  have hd9 : (9:ℕ)∣3^(m+2) := pow_dvd h2
  have h9 := hphase'.of_dvd hd9
  change (b'+12)%9=(x+12)%9 at h9
  exact packet_progression_at p' (by omega) hs (h9.trans hx) (hphase.trans hphase'.symm)

/-- A certified phase atom at arbitrary depth suffices for arbitrary
shrink, without a separate slope certificate. The conservative
fallback uses h extra roots besides the j required for shrink. -/
theorem atom_any_shrink_at {h o r x m s : ℕ} (a : Atom h o r x)
    (hm : m+2≤o) (hs : s<3^m)
    (hx : (x+12)%9=4)
    (hphase : (2:ℕ)^(812+66*s) ≡ x+12 [MOD 3^(m+2)]) (j : ℕ) :
    ∃ r' : ℕ, r'%3^m=s ∧ 3^m∣3^(39+19*(j+h)+o) ∧
      ∀ v : ℕ, ∃ C : ℕ,
        let B := parent (r'+3^(39+19*(j+h)+o)*v)
        0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
        EvenCoverActualParent.W C=81000*C ∧
        EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
        shortcutStep^[58+29*(j+h)+h] C=B ∧
        shortcutStep^[58+29*(j+h)+h] (9*C-1)=9*B-1 := by
  have hs0 := extra_roots_slope (n:=0) (h:=0) (o:=0) (by decide) (j+h)
  have hs1 : (2:ℕ)^((3+j)+(58+29*(j+h)+h))<3^(39+19*(j+h)) := by
    simpa only [Nat.add_zero,show 3+(j+h)+(58+29*(j+h))=
      (3+j)+(58+29*(j+h)+h) by omega] using hs0
  have hp : 1≤(3:ℕ)^o := by
    have hh : 0<(3:ℕ)^o := by positivity
    omega
  have hs2 : (3:ℕ)^(39+19*(j+h))≤3^(39+19*(j+h)+o) := by
    rw [pow_add (3:ℕ) (39+19*(j+h)) o]
    simpa only [mul_one] using Nat.mul_le_mul_left (3^(39+19*(j+h))) hp
  exact atom_progression_at a hm hs hx hphase (hs1.trans_le hs2)

/-- Sharper uniform bound for every grade residue mod9, using the
same nine atoms, and arbitrary cofinal strict shrink. -/
theorem every_mod9_sharp (j s : ℕ) (hs : s<9) :
    ∃ H O r : ℕ, H≤252+29*j ∧ O≤161+19*j ∧ r%9=s ∧ 9∣3^O ∧
    ∀ v : ℕ, ∃ C : ℕ,
      let B := parent (r+3^O*v)
      0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[H] C=B ∧
      shortcutStep^[H] (9*C-1)=9*B-1 := by
  obtain ⟨H,O,c,b,hH,hO,ho,p,hph⟩ := optimized_packets j s hs
  obtain ⟨r,hr,hd,hp⟩ := packet_progression p ho hs hph
  exact ⟨H,O,r,hH,hO,hr,hd,hp⟩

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


/-- The sharpened bounds hold also in every grade class modulo 9N
for N coprime to 3, by independent CRT refinement. -/
theorem every_residue_sharp (j N R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 3) :
    ∃ H O r : ℕ, H≤252+29*j ∧ O≤161+19*j ∧ r%9=R%9 ∧ r%N=R%N ∧ 9∣3^O ∧
    ∀ v : ℕ, ∃ C : ℕ,
      let B := parent (r+3^O*N*v)
      0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[H] C=B ∧
      shortcutStep^[H] (9*C-1)=9*B-1 := by
  obtain ⟨H,O,r,hh,hO,hr,hd,hp⟩ := every_mod9_sharp j (R%9) (Nat.mod_lt _ (by decide))
  obtain ⟨q,hq⟩ := select_grade N O r R hN hc
  have hz : (3^O*q)%9=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)
  refine ⟨H,O,r+3^O*q,hh,hO,?_,hq,hd,?_⟩
  · rw [Nat.add_mod,hr,hz,Nat.add_zero,Nat.mod_mod]
  intro v
  dsimp only
  have he : r+3^O*(q+N*v)=r+3^O*q+3^O*N*v := by ring
  rw [←he]
  exact hp (q+N*v)

#print axioms packet_progression_at
#print axioms atom_progression_at
#print axioms atom_any_shrink_at
#print axioms every_mod9_sharp
#print axioms every_residue_sharp
end CollatzConjecture.PureDirectPrefixPolicy
