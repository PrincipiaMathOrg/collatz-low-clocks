import Collatz.Community.Ledger.TriplingLowerFirstShortTwoQuarter
import Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

namespace CollatzConjecture.TriplingLowerFirstSignedBands
open TriplingAffineRoute
open private valid sound from Collatz.Community.Ledger.TriplingLowerFirstShortTwoQuarter
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy upper terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

private theorem minusGate {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {g : ℕ}
    (bin : g%16=8) (ter : g%81=73 ∨ g%81=46) (excl : ¬2^40∣g+8) : W g≤g := by
  have ex : g%1099511627776≠1099511627768 := by
    intro eq;apply excl;exact ⟨g/1099511627776+1,by omega⟩
  have avoid {m r j : ℕ} (divis : j∣m) (bad : g%j≠r%j) : g%m≠r := by
    intro eq;exact bad ((Nat.mod_mod_of_dvd g divis).symm.trans (congrArg (·%j) eq))
  have binBad {m r : ℕ} (divis : 16∣m) (bad : r%16≠8) : g%m≠r := avoid divis (bin ▸ Ne.symm bad)
  have terBad {r : ℕ} (a : 73≠r%81) (b : 46≠r%81) : g%4782969≠r :=
    avoid (by decide : 81∣4782969) (ter.elim (fun w => w ▸ a) (fun w => w ▸ b))
  have raw : extendedTriplingWeight g=g := by
    simp only [extendedTriplingWeight,binBad (by decide : 16∣8192) (by decide : 2031%16≠8),
      binBad (by decide : 16∣16) (by decide : 1%16≠8),terBad (r:=1) (by decide) (by decide),
      terBad (r:=4782952) (by decide) (by decide),ex,
      binBad (by decide : 16∣1099511627776) (by decide : 1099511627759%16≠8),
      binBad (by decide : 16∣1099511627776) (by decide : 1099511627775%16≠8),
      binBad (by decide : 16∣1099511627776) (by decide : 0%16≠8),ite_false,one_mul]
  exact hw.2.2 _ raw (Or.inl (avoid (by decide : 4∣4) (by clear * -bin;omega)))
    (binBad (by decide) (by decide))

private abbrev p0_b : Form := (4950438434492761921912731667, 5646733123551136024526585856)
private abbrev p0_a : Form := (15859290316751470200033902575, 18089949230282716531698696192)
private abbrev p0_g : Form := (3262677365812092509462239864, 3721583168194563820184970816)
private abbrev p0_n : Form := (120839902437484907757860735, 137836413636835697043887808)
private abbrev p0_qg : Form := (29364096292308832585160158775, 33494248513751074381664737344)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem band0 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 8*d=3*c+1)
    (deep : 128∣d) (cap : ¬2^41∣d) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨z,zz⟩:=deep
  have line : 717897987691852588770249*k+433529639941239699053435=131072*z := by linarith only [physical,shape,coord,zz]
  have kr : k%131072=114909 := residue (r:=114909) (by decide) line (by decide)
  let i:=k/131072
  have kk : k=114909+131072*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value p0_b i := by dsimp [p0_b,value];linarith only [physical,parent,kk]
  have vv : v=178073339715607+203119913336832*i := by linarith only [physical,kk]
  have dd : d=80559934958323271838573824+91890942424557131362591872*i := by linarith only [physical,shape,coord,kk]
  have ab : 81*(2^40*v)-17=value p0_a i := by rw [vv];dsimp [p0_a,value];clear * -i;omega
  have tr : (2^40*v)%729=1 := by rw [physical,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  apply (geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl B) below).mpr
  rw [ab]
  have budget : TriplingAgreementBelowWith W P (value p0_b i) := bb ▸ below
  let g:=value p0_g i
  have gb : g%16=8 := by dsimp [g,p0_g,value];clear * -i;omega
  have gt : g%81=73 := by dsimp [g,p0_g,value];clear * -i;omega
  have ident : 81*d=2*(g+8) := by rw [dd];dsimp [g,p0_g,value];ring
  have ex : ¬2^40∣g+8 := by
    rintro ⟨u,hu⟩;apply cap
    apply (show (2^41).Coprime 81 by decide).dvd_of_dvd_mul_left
    exact ⟨u,by rw [ident,hu];ring⟩
  have light:=minusGate hw gb (Or.inl gt) ex
  have price : g<B := by rw [bb];dsimp [g,p0_g,p0_b,value];clear * -i;omega
  have gate:=below g (by dsimp [g,p0_g,value];positivity) (by clear * -gt;omega)
    (light.trans_lt (price.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qu : 9*g-1=value p0_qg i := by dsimp [g,p0_g,p0_qg,value];clear * -i;omega
  rw [qu] at gate
  have fee:=terminal hp hw p0_b p0_n (by decide) i budget
  have top:=join hp p0_a p0_qg 58 5 (by decide) i
  exact top.trans (gate.symm.trans ((join hp p0_g p0_n 3 3 (by decide) i).trans fee))

private abbrev p2_b : Form := (3125176067407384945234704403, 5646733123551136024526585856)
private abbrev p2_a : Form := (10011855555790943664885202927, 18089949230282716531698696192)
private abbrev p2_g : Form := (3089557022342551911925939864, 5582374752291845730277456224)
private abbrev p2_n : Form := (57214018932269479850480367, 103377310227626772782915856)
private abbrev p2_j : Form := (241099404883308425378155951, 435631134457159733867102208)
private abbrev p2_qg : Form := (27806013201082967207333458775, 50241372770626611572497106016)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem band2 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 32*d=27*c+4)
    (deep : 32∣d) (cap : ¬2^40∣d) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨z,zz⟩:=deep
  have line : 6461081889226673298932241*k+3901766759471157291480275=131072*z := by linarith only [physical,shape,coord,zz]
  have kr : k%131072=72541 := residue (r:=72541) (by decide) line (by decide)
  let i:=k/131072
  have kk : k=72541+131072*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value p2_b i := by dsimp [p2_b,value];linarith only [physical,parent,kk]
  have vv : v=112416414603799+203119913336832*i := by linarith only [physical,kk]
  have dd : d=114428037864538959700960736+206754620455253545565831712*i := by linarith only [physical,shape,coord,kk]
  have ab : 81*(2^40*v)-17=value p2_a i := by rw [vv];dsimp [p2_a,value];clear * -i;omega
  have tr : (2^40*v)%729=1 := by rw [physical,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  apply (geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl B) below).mpr
  rw [ab]
  have budget : TriplingAgreementBelowWith W P (value p2_b i) := bb ▸ below
  let g:=value p2_g i
  have gb : g%16=8 := by dsimp [g,p2_g,value];clear * -i;omega
  have gt : g%81=46 := by dsimp [g,p2_g,value];clear * -i;omega
  have ident : 27*d=1*(g+8) := by rw [dd];dsimp [g,p2_g,value];ring
  have ex : ¬2^40∣g+8 := by
    rintro ⟨u,hu⟩;apply cap
    apply (show (2^40).Coprime 27 by decide).dvd_of_dvd_mul_left
    exact ⟨u,by rw [ident,hu];ring⟩
  have light:=minusGate hw gb (Or.inr gt) ex
  have price : g<B := by rw [bb];dsimp [g,p2_g,p2_b,value];clear * -i;omega
  have gate:=below g (by dsimp [g,p2_g,value];positivity) (by clear * -gt;omega)
    (light.trans_lt (price.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qu : 9*g-1=value p2_qg i := by dsimp [g,p2_g,p2_qg,value];clear * -i;omega
  rw [qu] at gate
  have fee:=terminal hp hw p2_b p2_n (by decide) i budget
  have top:=join hp p2_a p2_qg 59 5 (by decide) i
  have child:=buy hw p2_b p2_j (by decide) i budget
  exact top.trans (gate.symm.trans ((join hp p2_g p2_j 3 12 (by decide) i).trans
    (child.trans ((join hp (upper p2_j) p2_n 11 1 (by decide) i).trans fee))))

private abbrev parent2 : Form := (996622370443773123489331219, 1411683280887784006131646464)
private def path2 : List ℕ := [2,2,1,1,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,1,1,1,1,2,1,1,1,2,0,0,3,0,0,3,0,3,0,3,3,3,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem leaf2 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 16*d=9*c+2) (row : d%16=2)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have dd : d=2+16*(d/16) := by rw [←row];exact (Nat.mod_add_div _ _).symm
  have line : 2153693963075557766310747*k+1300588919823719097156081=32768*(d/16) := by
    linarith only [physical,shape,coord,dd]
  have kr : k%32768=23133 := residue (r:=23133) (by decide) line (by decide)
  let i:=k/32768
  have kk : k=23133+32768*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value parent2 i := by dsimp [parent2,value];linarith only [physical,parent,kk]
  have alone : P (value (1,0) i)↔P 1 := by simp [value]
  have hit:=sound hp hw parent2 parent2 (1,0) (1,0) path2 (by decide) i (bb ▸ below) alone alone
  have br : 9*B-1=value (8969601333993958111403980970, 12705149527990056055184818176) i := by dsimp [parent2,value] at bb ⊢;clear * -bb;omega
  have right:=(join hp (8969601333993958111403980970, 12705149527990056055184818176) (35849728521751, 50779978334208) 51 0 (by decide) i).trans
    (terminal hp hw parent2 (35849728521751, 50779978334208) (by decide) i (bb ▸ below))
  rw [br,bb];exact hit.trans right.symm

private abbrev parent26 : Form := (1702464010887665126555154451, 2823366561775568012263292928)
private abbrev source26 : Form := (1329825389496509999537483579, 2205382618189371152702204928)
private def path26 : List ℕ := [2,2,1,2,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,5,2,2,2,2,2,1,2,0,0,3,3,3,3,5,1,1,1,1,2,0,0,3,3,3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem leaf26 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 16*d=9*c+2) (row : d%32=26)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have dd : d=26+32*(d/32) := by rw [←row];exact (Nat.mod_add_div _ _).symm
  have line : 2153693963075557766310747*k+1300588919823719097106929=65536*(d/32) := by
    linarith only [physical,shape,coord,dd]
  have kr : k%65536=39517 := residue (r:=39517) (by decide) line (by decide)
  let i:=k/65536
  have kk : k=39517+65536*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value parent26 i := by dsimp [parent26,value];linarith only [physical,parent,kk]
  have alone : P (value (1,0) i)↔P 1 := by simp [value]
  have hit:=sound hp hw parent26 source26 (1,0) (1,0) path26 (by decide) i (bb ▸ below) alone alone
  have ce : c=73879188305361666640971310+122521256566076175150122496*i := by linarith only [physical,shape,kk]
  have st : 18*c-1=value source26 i := by rw [ce];dsimp [source26,value];clear * -i;omega
  obtain ⟨_,_,lower,_,_,equiv⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below
  rw [←st] at hit
  exact equiv.mpr (lower.trans hit.symm)

private abbrev parent10 : Form := (290780729999881120423507987, 5646733123551136024526585856)
private abbrev source10 : Form := (227134080401824423186381115, 4410765236378742305404409856)
private def path10 : List ℕ := [2,2,1,2,2,1,1,1,1,1,2,0,0,3,3,0,3,3,3,0,3,3,0,3,0,3,0,0,0,0,3,3,0,0,0,3,3,3,0,3,3,3,3,0,0,0,3,3,3,0,3,3,3,3,4,1,2,2,1,1,2,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem leaf10 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 16*d=9*c+2) (row : d%64=10)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have dd : d=10+64*(d/64) := by rw [←row];exact (Nat.mod_add_div _ _).symm
  have line : 2153693963075557766310747*k+1300588919823719097139697=131072*(d/64) := by
    linarith only [physical,shape,coord,dd]
  have kr : k%131072=6749 := residue (r:=6749) (by decide) line (by decide)
  let i:=k/131072
  have kk : k=6749+131072*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value parent10 i := by dsimp [parent10,value];linarith only [physical,parent,kk]
  have alone : P (value (1,0) i)↔P 1 := by simp [value]
  have hit:=sound hp hw parent10 source10 (1,0) (1,0) path10 (by decide) i (bb ▸ below) alone alone
  have ce : c=12618560022323579065910062+245042513132152350300244992*i := by linarith only [physical,shape,kk]
  have st : 18*c-1=value source10 i := by rw [ce];dsimp [source10,value];clear * -i;omega
  obtain ⟨_,_,lower,_,_,equiv⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below
  rw [←st] at hit
  exact equiv.mpr (lower.trans hit.symm)

private abbrev parent42 : Form := (3114147291775449132686800915, 5646733123551136024526585856)
private abbrev source42 : Form := (2432516698591195575888586043, 4410765236378742305404409856)
private def path42 : List ℕ := [2,2,1,2,2,1,1,1,1,1,1,3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem leaf42 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 16*d=9*c+2) (row : d%64=42)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have dd : d=42+64*(d/64) := by rw [←row];exact (Nat.mod_add_div _ _).symm
  have line : 2153693963075557766310747*k+1300588919823719097074161=131072*(d/64) := by
    linarith only [physical,shape,coord,dd]
  have kr : k%131072=72285 := residue (r:=72285) (by decide) line (by decide)
  let i:=k/131072
  have kk : k=72285+131072*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value parent42 i := by dsimp [parent42,value];linarith only [physical,parent,kk]
  have alone : P (value (1,0) i)↔P 1 := by simp [value]
  have hit:=sound hp hw parent42 source42 (1,0) (1,0) path42 (by decide) i (bb ▸ below) alone alone
  have ce : c=135139816588399754216032558+245042513132152350300244992*i := by linarith only [physical,shape,kk]
  have st : 18*c-1=value source42 i := by rw [ce];dsimp [source42,value];clear * -i;omega
  obtain ⟨_,_,lower,_,_,equiv⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below
  rw [←st] at hit
  exact equiv.mpr (lower.trans hit.symm)

/-- Original-parent agreement for two dyadic valuation bands and every middle-chart
    input for which the signed coordinate is twice an odd number congruent to one modulo four. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35)
    (sector : (8*d=3*c+1 ∧ 128∣d ∧ ¬2^41∣d) ∨
      (16*d=9*c+2 ∧ d%8=2) ∨ (32*d=27*c+4 ∧ 32∣d ∧ ¬2^40∣d))
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  rcases sector with ⟨a,b,c⟩|⟨a,b⟩|⟨a,b,c⟩
  · exact band0 hp hw physical parent shape a b c below
  · by_cases first : d%16=2
    · exact leaf2 hp hw physical parent shape a first below
    by_cases second : d%32=26
    · exact leaf26 hp hw physical parent shape a second below
    by_cases third : d%64=10
    · exact leaf10 hp hw physical parent shape a third below
    exact leaf42 hp hw physical parent shape a (by clear * -b first second third;omega) below
  · exact band2 hp hw physical parent shape a b c below

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstSignedBands
