import Collatz.Community.Ledger.GapSixPhysicalReturn

namespace CollatzConjecture.ClockTwo4510LastExit
open Function
set_option maxHeartbeats 400000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem word (a h p b s t : ℕ)
    (v : shortcutStep^[h] a=b) (m : shortcutSlope h a=p) :
    shortcutStep^[h] (a+2^h*(s*t))=b+(p*s)*t := by
  rw [shortcutIterate_add_pow,v,m,Nat.mul_assoc]

private theorem reject {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (d : n%8=4) (a : n%81≠1) (b : n%81≠64) : W n ≤ n := by
  have ext : extendedTriplingWeight n=n := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%8192≠2031),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%16≠1),
        ite_eq_right (reject (k:=81) (by decide) a : n%4782969≠1),
        ite_eq_right (reject (k:=81) (by decide) b : n%4782969≠4782952),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627759),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627768),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627775),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠0),one_mul]
  exact hw.2.2 n ext (Or.inl (by omega)) (by omega)


private theorem originalWords (j : ℕ) :
    shortcutStep^[14] (18445726+18874368*j)=66479606+68024448*j ∧
    shortcutStep^[14] (166011533+169869312*j)=7386623+7558272*j ∧
    shortcutStep^[8] (7781788+7962624*j)=7386623+7558272*j ∧
    shortcutStep^[15] (70036091+71663616*j)=1558115+1594323*j ∧
    shortcutStep^[3] (461663+472392*j)=1558115+1594323*j := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 18445726 14 59049 66479606 1152 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 166011533 14 729 7386623 10368 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 7781788 8 243 7386623 31104 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 70036091 15 729 1558115 2187 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 461663 3 27 1558115 59049 j (by decide) (by decide)

/-- At every low parent in the long signed ladder, the original upper parent
arm joins an original-price interval donor through an admitted light gate. -/
theorem lowLadderPaidLower {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    W (7781788+7962624*j)<W (18445726+18874368*j) ∧
    38*(461663+472392*j)<18445726+18874368*j ∧
    (P (9*(18445726+18874368*j)-1) ↔ P 1) ∧
    (P (18445726+18874368*j) ↔ P (81*(820736+839808*j)-10)) := by
  obtain ⟨a,b,c,d,e⟩ := originalWords j
  have lb := (extendedTriplingWeight_ge (18445726+18874368*j)).trans (hw.1 _)
  have lc := light hw (n:=7781788+7962624*j) (by clear * -; omega)
    (by clear * -; omega) (by clear * -; omega)
  have fee := lc.trans_lt ((show 7781788+7962624*j<18445726+18874368*j by clear * -; omega).trans_le lb)
  have nb : 38*(461663+472392*j)<18445726+18874368*j := by clear * -; omega
  have gate := below _ (by clear * -; omega : 0<7781788+7962624*j) (by clear * -; omega) fee
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (by clear * -; omega : 0<461663+472392*j) (nb.trans_le lb)
  have pa := label hp 14 (18445726+18874368*j)
  have pb := label hp 14 (166011533+169869312*j)
  have pc := label hp 8 (7781788+7962624*j)
  have pd := label hp 15 (70036091+71663616*j)
  have pe := label hp 3 (461663+472392*j)
  rw [a] at pa
  rw [b] at pb
  rw [c] at pc
  rw [d] at pd
  rw [e] at pe
  rw [show 9*(7781788+7962624*j)-1=70036091+71663616*j by clear * -; omega] at gate
  rw [show 9*(18445726+18874368*j)-1=166011533+169869312*j by clear * -; omega,
      show 81*(820736+839808*j)-10=66479606+68024448*j by clear * -; omega]
  exact ⟨fee,nb,pb.trans (pc.symm.trans (gate.trans (pd.trans (pe.symm.trans paid)))),pa⟩

#print axioms lowLadderPaidLower

private theorem threeStep (v : ℕ) (pos : 2≤v) :
    shortcutStep^[3] (8*v-10)=9*v-10 := by
  have eq : v=2+(v-2) := by omega
  let s := v-2
  have ent : 8*v-10=6+8*s := by dsimp [s]; omega
  have out : 9*v-10=8+9*s := by dsimp [s]; omega
  rw [ent,out]
  simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
    word 6 3 9 8 1 s (by decide) (by decide)

/-- Each three-step lap about −10 changes the binary factor 8 into the
ternary factor 9. The clock is unrestricted. -/
theorem lowLadderThreeStepIterate (i v : ℕ) (pos : 2≤v) :
    shortcutStep^[3*i] (8^i*v-10)=9^i*v-10 := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    have g8 : 1≤8^i := Nat.one_le_pow _ _ (by decide)
    have sx : 2≤8^i*v := by calc
      _ ≤ 1*v := by simpa using pos
      _ ≤ _ := Nat.mul_le_mul_right v g8
    have ar : 8^(i+1)*v=8*(8^i*v) := by ring
    have ar' : 9*(8^i*v)=8^i*(9*v) := by ring
    have bg : 2≤9*v := by omega
    have endEq : 9^i*(9*v)=9^(i+1)*v := by ring
    rw [Nat.mul_succ,iterate_add_apply,ar,threeStep _ sx,ar',ih _ bg,endEq]

private theorem ladderCrest (i l v j : ℕ)
    (shape : 820736+839808*j=2^(3*i+l)*v) (hv : 0<v) :
    shortcutStep^[3*i] (81*(820736+839808*j)-10)=2^l*(3^(2*i+4)*v)-10 := by
  have a : 2^(3*i+l)=8^i*2^l := by rw [pow_add,pow_mul]; rfl
  have b : 3^(2*i+4)=9^i*81 := by rw [pow_add,pow_mul]; rfl
  have pos : 2≤81*2^l*v := by
    have p : 0<2^l := pow_pos (by decide) _
    have q : 0<2^l*v := Nat.mul_pos p hv
    rw [Nat.mul_assoc]; omega
  have ent : 81*(820736+839808*j)=8^i*(81*2^l*v) := by rw [shape,a]; ring
  have out : 9^i*(81*2^l*v)=2^l*(3^(2*i+4)*v) := by rw [b]; ring
  rw [ent,lowLadderThreeStepIterate _ _ pos,out]

private theorem postexitOddRun (q v : ℕ) (hv : 0 < v) :
    shortcutStep^[q] (2^q*v-1)=3^q*v-1 := by
  induction q generalizing v with
  | zero => simp
  | succ q ih =>
    have first (a : ℕ) (ha : 0 < a) : shortcutStep (2*a-1)=3*a-1 := by
      have hodd : ¬ Even (2*a-1) := by rw [Nat.even_iff]; omega
      rw [shortcutStep,ite_eq_right hodd]; omega
    rw [iterate_succ_apply, pow_succ,show 2^q*2*v=2*(2^q*v) by ring,
      first _ (by positivity),show 3*(2^q*v)=2^q*(3*v) by ring,ih _ (by omega),pow_succ]
    ring_nf

private theorem postexitWords (R : ℕ) :
    (R%32=21 → shortcutStep^[6] (2*R-10)=shortcutStep^[5] (R-1)) ∧
    (R%64=13 → shortcutStep^[8] (4*R-10)=shortcutStep^[6] (R-1)) ∧
    (R%512=295 → shortcutStep^[12] (8*R-10)=shortcutStep^[9] (3*R-1)) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    let k := R/32
    have xy : R=21+32*k := by dsimp [k]; omega
    have a := word 32 6 3 2 1 k (by decide) (by decide)
    have b := word 20 5 3 2 1 k (by decide) (by decide)
    rw [show 2*R-10=32+2^6*(1*k) by omega,show R-1=20+2^5*(1*k) by omega,a,b]
  · intro h
    let k := R/64
    have xy : R=13+64*k := by dsimp [k]; omega
    have a := word 42 8 9 2 1 k (by decide) (by decide)
    have b := word 12 6 9 2 1 k (by decide) (by decide)
    rw [show 4*R-10=42+2^8*(1*k) by omega,show R-1=12+2^6*(1*k) by omega,a,b]
  · intro h
    let k := R/512
    have xy : R=295+512*k := by dsimp [k]; omega
    have a := word 2350 12 81 47 1 k (by decide) (by decide)
    have b := word 884 9 27 47 3 k (by decide) (by decide)
    rw [show 8*R-10=2350+2^12*(1*k) by omega,show 3*R-1=884+2^9*(3*k) by omega,a,b]

/-- Each last-exit condition gives an ordinary contact with a donor below the original interval. -/
theorem lowLadderPostexitPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i l v j : ℕ) (hi : 4 ≤ i) (hv : 0 < v)
    (shape : 820736+839808*j=2^(3*i+l)*v)
    (guard : (l=1 ∧ (3^(2*i+4)*v)%32=21) ∨
      (l=2 ∧ (3^(2*i+4)*v)%64=13) ∨ (l=3 ∧ (3^(2*i+4)*v)%512=295))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    P (2^l*(3^(2*i+4)*v)-10) ↔ P 1 := by
  let R := 3^(2*i+4)*v
  have paid (n : ℕ) (hpos : 1 ≤ n) (hn : n+1 ≤ 3*i+l) : P (3^n*v-1) ↔ P 1 := by
    have hcap := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    rw [pow_succ] at hcap
    have cap : 2*(2^n*v) ≤ 820736+839808*j := by rw [shape]; nlinarith only [hcap]
    have donor : 0 < 2^n*v-1 := by
      have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) hpos
      have hh := Nat.mul_le_mul_left (2^n) (show 1 ≤ v by omega)
      simp only [Nat.mul_one] at hh
      omega
    have hcost : 38*(2^n*v-1) < 18445726+18874368*j := by clear * - cap; omega
    have cheap := TriplingInitialInterval38.initial_interval hp hw below donor
      (hcost.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
    have transfer := label hp n (2^n*v-1)
    rw [postexitOddRun n v hv] at transfer
    exact transfer.symm.trans cheap
  have joins := postexitWords R
  rcases guard with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have linked := (label hp 6 (2*R-10)).trans
      ((show P (shortcutStep^[6] (2*R-10)) ↔ P (shortcutStep^[5] (R-1)) by rw [joins.1 h]).trans
      (label hp 5 (R-1)).symm)
    exact linked.trans (paid (2*i+4) (by omega) (by omega))
  · have linked := (label hp 8 (4*R-10)).trans
      ((show P (shortcutStep^[8] (4*R-10)) ↔ P (shortcutStep^[6] (R-1)) by rw [joins.2.1 h]).trans
      (label hp 6 (R-1)).symm)
    exact linked.trans (paid (2*i+4) (by omega) (by omega))
  · have linked := (label hp 12 (8*R-10)).trans
      ((show P (shortcutStep^[12] (8*R-10)) ↔ P (shortcutStep^[9] (3*R-1)) by rw [joins.2.2 h]).trans
      (label hp 9 (3*R-1)).symm)
    have ep : 3*R=3^(2*i+4+1)*v := by dsimp [R]; rw [pow_succ]; ring
    rw [ep] at linked
    exact linked.trans (paid (2*i+4+1) (by omega) (by omega))

#print axioms lowLadderPostexitPaid

/-- At each of the three exact last-exit phases of the signed low ladder, a
cofactor residue joins a paid crest under the original parent budget. The
ordinary clock preceding this last exit is three times the unrestricted lap
count. Both the original parent and its physical gap-six pair agree. -/
theorem lowLadderOriginalComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i l v j : ℕ) (hi : 4 ≤ i) (hv : 0<v)
    (shape : 820736+839808*j=2^(3*i+l)*v)
    (guard : (l=1 ∧ (3^(2*i+4)*v)%32=21) ∨
      (l=2 ∧ (3^(2*i+4)*v)%64=13) ∨ (l=3 ∧ (3^(2*i+4)*v)%512=295))
    (below : TriplingAgreementBelowWith W P (4510+9216*(2001+2048*j))) :
    shortcutStep^[3*i+14] (4510+9216*(2001+2048*j))=2^l*(3^(2*i+4)*v)-10 ∧
    (P (4510+9216*(2001+2048*j)) ↔ P (9*(4510+9216*(2001+2048*j))-1)) ∧
    (P (9632+19683*(2001+2048*j)) ↔ P (9632+19683*(2001+2048*j)+6)) := by
  have bform : 4510+9216*(2001+2048*j)=18445726+18874368*j := by ring
  obtain ⟨_,_,pair⟩ := GapSixPhysicalReturn.gapSixParentGeometry hp hw
    (GapSixPhysicalReturn.GapSixParent.low (2001+2048*j)) below
  rw [bform] at below pair ⊢
  obtain ⟨_,_,upper,lower⟩ := lowLadderPaidLower hp hw j below
  have first := (originalWords j).1
  rw [show 66479606+68024448*j=81*(820736+839808*j)-10 by clear * -; omega] at first
  have last := ladderCrest i l v j shape hv
  have paid := lowLadderPostexitPaid hp hw i l v j hi hv shape guard below
  have route := label hp (3*i) (81*(820736+839808*j)-10)
  rw [last] at route
  have h := lower.trans (route.trans (paid.trans upper.symm))
  exact ⟨by rw [iterate_add_apply,first,last],h,pair.mp h⟩

#print axioms lowLadderOriginalComparison

end CollatzConjecture.ClockTwo4510LastExit
