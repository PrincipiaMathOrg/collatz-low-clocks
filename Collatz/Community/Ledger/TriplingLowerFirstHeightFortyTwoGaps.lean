import Collatz.Community.Ledger.TriplingLowerFirstHeightFortyTwoFinalQuarter
import Collatz.Community.Ledger.TriplingLowerFirstCommonAffineGap

/-! At height 42 the cofactor 2003 modulo 2048 has two equivalent gap endpoints
at the original weight, with both neighboring positive labels paid. -/
namespace CollatzConjecture.TriplingLowerFirstHeightFortyTwoGaps
open TriplingAffineRoute
open private link buy upper terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private crtLine from Collatz.Community.Ledger.TriplingLowerFirstHeightFortyTwo
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
set_option maxRecDepth 6000
private def nb : Form := (58996597349069188378603689655075154231410, 323257909929174534292273980721360271853387)
private def wa : Form := (235986389396276753514414758620300616925641, 1293031639716698137169095922885441087413548)
private def plusSite : Form := (530969376141622695407433206895676388082691, 2909321189362570808630465826492242446680483)
private def f : Form := (530969376141622695407433206895676388082692, 2909321189362570808630465826492242446680483)
private def ff : Form := (4778724385274604258666898862061087492744230, 26183890704263137277674192438430182020124347)
private def parent : Form := (1160312175394476416676732232000025256425491, 6357656297771383287706849151302019416326144)
private def lo : Form := (906340798227491051376882865030564948602115, 4966080168743510388591449705204958986502144)
private def hi : Form := (906340798227491051376882865030564948602119, 4966080168743510388591449705204958986502144)
private def big : Form := (3717191495489824106355488366285237161820143, 20367472153163108276681951797701440132087808)
private def cheap : Form := (179262707151322535993223783096317378559, 982227630843128292664060175429274697728)
private def lg : Form := (1147087572756668361898867376054308763074558, 6285195213566005335561053533150026217291776)
private def ug : Form := (10323788154810015257089806384488778867671021, 56566756922094048020049481798350235955625984)
private def scale : Form := (279687572617809485646713787994430360800759, 1532481943367938532941150723419782029527168)
private def scaleup : Form := (2517188153560285370820424091949873247206830, 13792337490311446796470356510778038265744512)

private theorem routes {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ) (below : TriplingAgreementBelowWith W P (value parent n)) :
    (P (value wa n)↔P 1) ∧ (P (value plusSite n)↔P 1) ∧ (P (value big n)↔P (value f n)) ∧
      (P (value hi n)↔P (value ff n)) := by
  have p:=terminal hp hw parent cheap (by decide) n below
  have h₁:=buy hw parent scale (by decide) n below
  have h₂:=buy hw parent lg (by decide) n below
  exact ⟨(link hp cheap wa 99 0 (by decide) n).symm.trans p,
    (link hp (upper scale) plusSite 7 0 (by decide) n).symm.trans (h₁.symm.trans
      ((link hp scale cheap 2 96 (by decide) n).trans p)),
    link hp big f 109 0 (by decide) n,
    (link hp hi lg 6 0 (by decide) n).trans (h₂.trans (link hp (upper lg) ff 55 0 (by decide) n))⟩

private theorem logic {L U Q G A D O : Prop} (p : L↔O) (l : Q↔(L↔U))
    (g : Q↔(G↔O)) (a : G↔A) (d : U↔D) : A↔D := by
  by_cases h : O <;> tauto

/-- At the original rank the parent has the label comparison at either of two successive
gap sites. The two neighboring positive forms are individually funded. -/
theorem chart {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (phys : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745) (fac : Y=2^42*u) (row : u%2048=2003)
    (below : TriplingAgreementBelowWith W P B) :
    let b:=(3^33*u-505)/2048
    b%729=376 ∧ 19*b<B ∧ (P (4*b+1)↔P 1) ∧ (P (9*b+1)↔P 1) ∧
    (P (9*b+2)↔P (81*b+20)) ∧ ((P B↔P (9*B-1))↔(P (9*b+2)↔P 1)) := by
  let b:=(3^33*u-505)/2048
  change b%729=376 ∧ 19*b<B ∧ (P (4*b+1)↔P 1) ∧ (P (9*b+1)↔P 1) ∧
    (P (9*b+2)↔P (81*b+20)) ∧ ((P B↔P (9*B-1))↔(P (9*b+2)↔P 1))
  have base : 3^54*k+35115900835240415623320427=2^56*u := by linarith only [phys,axis,fac]
  have ur : u=2003+2048*(u/2048) := by rw [←row]; exact (Nat.mod_add_div _ _).symm
  have cr:=crtLine base ur (show 35115900835240415623320427=2^56*2003+35115756503879557653664619 by decide) (show 2^56*2048=2^67 by decide)
  have kr: k%2^67=26933172531033563997 := residue (r:=26933172531033563997) (by decide) cr (by decide)
  let n:=k/2^67
  have kk : k=26933172531033563997+2^67*n := by dsimp [n]; rw [←kr]; exact (Nat.mod_add_div _ _).symm
  have vv : v=41737851489177564157457971735+228692691503821008993326727168*n := by rw [phys,kk];ring
  have uu : u=21734793122744962789717104595+119090661382226042245919066112*n := by rw [kk] at base;linarith only [base]
  have bc : b=58996597349069188378603689655075154231410+323257909929174534292273980721360271853387*n := by dsimp [b];rw [uu];clear * -n;omega
  have bb : B=value parent n := by dsimp [parent,value];rw [vv] at par;linarith only [par]
  obtain ⟨pp,pq,bg,uq⟩:=routes hp hw n (bb ▸ below)
  let c:ℕ:=50352266568193947298715714723920274922340+275893342707972799366191650289164388139008*n
  have cv:512*c=3^31*v+35 := by dsimp [c];rw [vv];ring
  obtain ⟨_,_,paid,_,_,small⟩:=TriplingLowerFirstSmallGap.transfer hp hw phys par cv below
  have tr : (2^40*v)%729=1 := by rw [phys,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  have large:=geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) par (le_refl _) below
  have e₁ : value wa n=4*b+1 := by dsimp [wa,value];rw [bc];ring
  have e₂ : value plusSite n=9*b+1 := by dsimp [plusSite,value];rw [bc];ring
  have e₃ : value f n=9*b+2 := by dsimp [f,value];rw [bc];ring
  have e₄ : value ff n=81*b+20 := by dsimp [ff,value];rw [bc];ring
  have e₅ : value hi n=18*c-1 := by dsimp [hi,value,c];clear * -n;omega
  have e₆ : value big n=81*(2^40*v)-17 := by dsimp [big,value];rw [vv];clear * -n;omega
  rw [e₁] at pp
  rw [e₂] at pq
  rw [e₃,e₆] at bg
  rw [e₄,e₅] at uq
  refine ⟨by rw [bc];clear * -n;omega,by rw [bb,bc];dsimp [parent,value];clear * -n;omega,pp,pq,?_,?_⟩
  · exact logic paid small large bg uq
  · exact large.trans (iff_congr bg Iff.rfl)
/-- The even common-gap comparison leaves the odd gap bases, exactly the
cofactors congruent to 4051 modulo 4096 on the hard height-42 chart. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (phys : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745) (fac : Y=2^42*u) (hard : (3^42*u)%4=3)
    (scope : u%4096≠4051) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  by_cases row : u%2048=2003
  · let b:=(3^33*u-505)/2048
    obtain ⟨tr,fee,lo4,lo9,nextPair,parentPair⟩:=chart hp hw phys par axis fac row below
    change b%729=376 at tr
    have tri : b%81=52 := (show b≡376 [MOD 729] from tr).of_dvd (by decide : 81∣729)
    have rem : u%4096=2003 := by clear * -row scope;omega
    have ur : u=2003+4096*(u/4096) := by rw [←rem];exact (Nat.mod_add_div _ _).symm
    have even : b%2=0 := by
      generalize u/4096=t at ur
      dsimp [b];rw [ur];clear * -t;omega
    rcases TriplingLowerFirstCommonAffineGap.even hp hw tri even fee.le lo4 lo9 below with h|h
    · exact parentPair.mpr h
    · exact parentPair.mpr (nextPair.trans h.2)
  · exact TriplingLowerFirstHeightFortyTwoFinalQuarter.agreement hp hw phys par axis fac hard row below

#print axioms chart
#print axioms agreement
end CollatzConjecture.TriplingLowerFirstHeightFortyTwoGaps
