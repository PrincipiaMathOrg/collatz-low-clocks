import Collatz.Community.Ledger.TriplingLowerFirstShortJointDoubling
import Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

/-! Signed transfers for low odd gaps in the second short cofactor. -/
namespace CollatzConjecture.TriplingLowerFirstShortOddSectors
open Function TriplingAffineRoute
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
open private price from Collatz.Community.Ledger.TriplingLowerFirstWidthFour

private abbrev db : ℕ := 636858123330339925642169
private abbrev ds : ℕ := 2153693963075557766310747
private def parentForm : Form := (26090114833421619273824275,88230205055486500383227904)
private def src : Fin 3 → Form
  | 0 => (83582638389687130886504431,282655456723167445807792128)
  | 1 => (20379459946570877620549403,68918206818417848521943904)
  | 2 => (102689000992858773556550117046446,347268368590571139189099996782592)
private def dst : Fin 3 → Form
  | 0 => (20379459946570877620549399,68918206818417848521943904)
  | 1 => (5217141746322144670860647108,17643060945514969221617639424)
  | 2 => (34229666997619591185516705682148,115756122863523713063033332260864)

private structure Row where
  modulus : ℕ
  residue : ℕ
  offset : ℕ
  site : Fin 3
  word : String

private def rows : Fin 10 → Row
  | 0 => ⟨8,3,6,2,"hooohhhohhhhoohoddiiiiddidiididd"⟩
  | 1 => ⟨32,9,16,2,"hooohhhohhhhoooohoddiiiiiiddidiididd"⟩
  | 2 => ⟨64,15,34,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhhhididiidiidiiddidddiddiiidiiiidddiiidiiiidddiiidiiiighoohhohhhhhhoooooooooooooooooooohodd"⟩
  | 3 => ⟨64,47,2,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhhoddiiidddiii"⟩
  | 4 => ⟨64,31,18,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhidgohhidiididddiiiidroooh"⟩
  | 5 => ⟨128,63,114,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhohoddiiiidddiii"⟩
  | 6 => ⟨256,127,50,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhohhidiidiidiidiiddidddiddiiidiiiidddiiidiiiidddiiidiiiighoohhohhhhhhoooooooooooooooooooohodd"⟩
  | 7 => ⟨512,255,178,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhohhidiidiidiidiiddididdgoohhhhhohohhoohhohoohhi"⟩
  | 8 => ⟨1024,511,946,1,"oohooohhhoooohhidiiddididddididddididd"⟩
  | 9 => ⟨1024,1023,434,0,"oooohooohhhoooohooohhhoooohooohhhoooohoohohohohhooohohhhhohhohoddiiddididddididddididd"⟩

private def operations (s : String) : List ℕ :=
  s.toList.map fun c => match c with
    | 'd' => 0 | 'h' => 1 | 'o' => 2 | 'i' => 3 | 'g' => 4 | 'r' => 5 | _ => 6

private def restrictForm (i : Fin 10) (f : Form) : Form :=
  (f.1+f.2*(rows i).offset,f.2*(rows i).modulus)

private def valid (i : Fin 10) : Bool :=
  let b:=restrictForm i parentForm
  match follow (price b) (restrictForm i (src (rows i).site)) (operations (rows i).word) with
  | none => false
  | some y => decide (y=restrictForm i (dst 0) ∨ y=restrictForm i (dst 1) ∨
      y=restrictForm i (dst 2) ∨ (0<y.1 ∧ 38*y.1<b.1 ∧ 38*y.2≤b.2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem verified (i : Fin 10) : valid i = true := by
  fin_cases i <;> decide +kernel

private theorem lattice (i : Fin 10) :
    ds.Coprime (rows i).modulus ∧ (rows i).modulus∣1024 ∧
    (rows i).offset<(rows i).modulus ∧ (db+ds*(rows i).offset)%(rows i).modulus=(rows i).residue := by
  fin_cases i <;> decide

private theorem choose (d : ℕ) (guard : d%16=15 ∨ d%8=3 ∨ d%32=9) :
    ∃ i : Fin 10, d%(rows i).modulus=(rows i).residue := by
  by_cases a : d%8=3
  · exact ⟨0,a⟩
  by_cases b : d%32=9
  · exact ⟨1,b⟩
  have h : d%16=15 := guard.resolve_right (not_or_intro a b)
  by_cases q : d%64=15
  · exact ⟨2,q⟩
  by_cases q' : d%64=47
  · exact ⟨3,q'⟩
  by_cases c : d%64=31
  · exact ⟨4,c⟩
  by_cases e : d%128=63
  · exact ⟨5,e⟩
  by_cases f : d%256=127
  · exact ⟨6,f⟩
  by_cases g : d%512=255
  · exact ⟨7,g⟩
  by_cases p : d%1024=511
  · exact ⟨8,p⟩
  refine ⟨9,?_⟩
  change d%1024=1023
  omega
private theorem atParameter (i : Fin 10) (f : Form) (j n : ℕ)
    (position : j=(rows i).offset+(rows i).modulus*n) :
    value (restrictForm i f) n=value f j := by
  dsimp only [value,restrictForm];rw [position];ring

private theorem sound {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {j d : ℕ} (de : d=db+ds*j)
    (guard : d%16=15 ∨ d%8=3 ∨ d%32=9)
    (known : ∀ i : Fin 3, P (value (dst i) j)↔P 1)
    (below : TriplingAgreementBelowWith W P (value parentForm j)) :
    ∃ i : Fin 3, P (value (src i) j)↔P 1 := by
  obtain ⟨i,active⟩:=choose d guard
  obtain ⟨cop,_,small,seed⟩:=lattice i
  have congr : db+ds*j ≡ db+ds*(rows i).offset [MOD (rows i).modulus] := by
    change (db+ds*j)%(rows i).modulus=(db+ds*(rows i).offset)%(rows i).modulus
    rw [←de,active,seed]
  have jr := Nat.ModEq.cancel_left_of_coprime cop.symm (Nat.ModEq.add_left_cancel' db congr)
  change j%(rows i).modulus=(rows i).offset%(rows i).modulus at jr
  rw [Nat.mod_eq_of_lt small] at jr
  let n:=j/(rows i).modulus
  have pos : j=(rows i).offset+(rows i).modulus*n := by
    rw [←jr];exact (Nat.mod_add_div j _).symm
  let x:=restrictForm i (src (rows i).site)
  let b:=restrictForm i parentForm
  let w:=operations (rows i).word
  have bval : value b n=value parentForm j := atParameter i parentForm j n pos
  rw [←bval] at below
  have rank:=(extendedTriplingWeight_ge (value b n)).trans (hw.1 _)
  have ask (a : Form) (pp : 0<value a n) (adm : value a n%9=1) (fee : price b a=true) :
      P (value a n)↔P (9*value a n-1) := by
    simp only [price,Bool.and_eq_true,decide_eq_true_eq] at fee
    have bal : value a n<value b n := by
      have slope:=Nat.mul_le_mul_right n fee.2.2
      dsimp only [value];omega
    exact below _ pp adm ((light_sound hw fee.1 n).trans_lt (bal.trans_le rank))
  have ok:=verified i
  change (match follow (price b) x w with
    | none => false
    | some y => decide (y=restrictForm i (dst 0) ∨ y=restrictForm i (dst 1) ∨
        y=restrictForm i (dst 2) ∨ (0<y.1 ∧ 38*y.1<b.1 ∧ 38*y.2≤b.2)))=true at ok
  cases path : follow (price b) x w with
  | none => simp [path] at ok
  | some y =>
    simp only [path,decide_eq_true_eq] at ok
    refine ⟨(rows i).site,?_⟩
    rw [←atParameter i _ j n pos]
    apply (walk_label hp ask w x y path).trans
    rcases ok with rfl|rfl|rfl|terminal
    · rw [atParameter i _ j n pos];exact known 0
    · rw [atParameter i _ j n pos];exact known 1
    · rw [atParameter i _ j n pos];exact known 2
    · apply TriplingInitialInterval38.initial_interval hp hw below
      · dsimp only [value];omega
      · apply LT.lt.trans_le _ rank
        dsimp only [value]
        nlinarith only [terminal.2.1,Nat.mul_le_mul_right n terminal.2.2]

/-- In the second short-cofactor coordinate, the entire depth-four crest and
the two indicated depth-one signed returns pay the original parent comparison. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 16*d=9*c+2)
    (sector : d%16=15 ∨ d%8=3 ∨ d%32=9) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  have dd : 8192*d=3^33*v+1339 := by linarith only [shape,coord]
  have dr : d ≡ db [MOD ds] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd ds 8192=1)
    change (8192*d)%ds=(8192*db)%ds
    have e : 3^33*v+1339=(3^33*935833603+1339)+ds*(4*k) := by rw [physical];dsimp only [ds];ring
    rw [dd,e,Nat.add_mul_mod_self_left];decide
  let j:=d/ds
  have de : d=db+ds*j := by
    have rem : d%ds=db := Eq.trans (show d%ds=db%ds from dr) (Nat.mod_eq_of_lt (by decide : db<ds))
    rw [←rem];exact (Nat.mod_add_div _ _).symm
  have ve : v=938493416983+3173748645888*j := by
    dsimp only [db,ds] at de;linarith only [de,dd]
  have ce : c=1132192219253937645586078+3828789267689880473441328*j := by
    dsimp only [db,ds] at de;linarith only [de,coord]
  have be : B=value parentForm j := by
    dsimp only [value,parentForm];linarith only [parent,ve]
  let s:=1411467665517159063+2337302235907620864*k
  let C:=2^40*v
  have fac : C=1+729*s := by dsimp only [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp only [s];rw [physical] at parent;linarith only [parent]
  have G := TriplingTiedDeepBridge.fundedPair hp hw (n:=243*s)
    (show 81∣243*s from ⟨3*s,by ring⟩)
    (show 128∣1+3*(243*s) by dsimp only [s];clear * -k;omega)
    (show 10+64*(243*s)<B by clear * -bb;omega) below
  have eqC : 1+3*(243*s)=C := by clear * -fac;omega
  rw [eqC] at G
  have vp : 0<v := by rw [physical];positivity
  have lower : P (3^41*v-1) ↔ P 1 := by
    have eq : 2*C=2^41*v := by dsimp only [C];ring
    exact (label hp (adaptive_odd_shift 41 v vp)).symm.trans (eq ▸ G.2)
  have smaller : P (3^33*v-1) ↔ P 1 := by
    apply (label hp (adaptive_odd_shift 33 v vp)).symm.trans
    exact TriplingInitialInterval38.initial_interval hp hw below (by clear * -vp;omega)
      ((show 38*(2^33*v-1)<B by clear * -vp parent;omega).trans_le
        ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have known (i : Fin 3) : P (value (dst i) j)↔P 1 := by
    fin_cases i
    · have paid:=(TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below).2.2.1
      convert paid using 2
      dsimp only [value,dst];rw [ce];clear * -j;omega
    · convert smaller using 2
      dsimp only [value,dst];rw [ve];clear * -j;omega
    · convert lower using 2
      dsimp only [value,dst];rw [ve];clear * -j;omega
  obtain ⟨i,hit⟩:=sound hp hw de sector known (be ▸ below)
  fin_cases i
  · apply (geometry hp hw (C:=C) (by rw [fac];clear * -s;omega)
      (show 16∣C by dsimp only [C];exact ⟨2^36*v,by ring⟩)
      parent (le_refl _) below).mpr
    convert hit using 2
    dsimp only [value,src,C];rw [ve];clear * -j;omega
  · obtain ⟨paid,iff⟩:=TriplingLowerFirstShortJointDoubling.transfer hp hw physical parent shape
      (Or.inr coord) below
    apply iff.mpr
    apply paid.trans
    apply Iff.symm
    convert hit using 2
    dsimp only [value,src];rw [de];dsimp only [db,ds];clear * -j;omega
  · have shortcut : P (9*C-1)↔P (3^42*v-1) := by
      rw [show 9*C=2^40*(9*v) by dsimp only [C];ring,
        show 3^42*v=3^40*(9*v) by ring]
      exact label hp (adaptive_odd_shift 40 (9*v) (by positivity))
    have lb : shortcutStep^[11] B=9*C-1 := by
      rw [show B=19+2^11*(9*s) by clear * -bb;omega,shortcutIterate_add_pow,
        show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide,fac];clear * -s;omega
    have rb : shortcutStep^[11] (9*B-1)=C := by
      rw [show 9*B-1=170+2^11*(81*s) by clear * -bb;omega,shortcutIterate_add_pow,
        show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,fac];ring
    have gr : P (3^42*v-1)↔P 1 := by
      convert hit using 2
      dsimp only [value,src];rw [ve];clear * -j;omega
    exact (label hp lb).trans (shortcut.trans (gr.trans ((label hp rb).trans G.1).symm))

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstShortOddSectors
