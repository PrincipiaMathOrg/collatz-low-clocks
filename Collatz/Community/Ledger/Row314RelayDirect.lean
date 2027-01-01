import Collatz.Community.Ledger.Row314RelayRegister

/-!
Thirty-eight signed progressions including the two initial sources.
All positions in the list are disjoint. Only smaller listed
implications are available at a selected buyer.
-/
namespace CollatzConjecture.Row314RelayDirect38
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE to_two)
open Row314RelayElevate (Stable)
open Row314RelayDrop (Down)
open Row314RelayChain (Hop Cell Pay walkOK bill path split_pay)
open Row314RelayRegister (Row Separate seeds start)
open Row314RelayArrows (Arrow Active Below)
open Row314RelayPins (paidAt Earlier Remaining Enough)
open Row314RelayBeam (price)
set_option maxRecDepth 70000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b u : ℕ} {s : Bool}

def fall0 : List Hop :=
  [⟨⟨715,573308928⟩,⟨1958072895811746982529,1570042899082081611640534563⟩,18,true,false,27,0⟩,
   ⟨⟨201937118583915,161919374795459002368⟩,⟨895323683498741191,717897987691852588770249⟩,18,false,true,0,0⟩,
   ⟨⟨7479152540145,5997013881313296384⟩,⟨33160136425879304,26588814358957503287787⟩,18,false,true,0,0⟩,
   ⟨⟨831016948905,666334875701477376⟩,⟨3684459602875481,2954312706550833698643⟩,18,false,true,0,0⟩,
   ⟨⟨61556811030,49358138940850176⟩,⟨409384400319499,328256967394537077627⟩,19,false,true,0,0⟩,
   ⟨⟨20518937010,16452712980283392⟩,⟨45487155591056,36472996377170786403⟩,19,false,true,0,0⟩,
   ⟨⟨379980315,304679870005248⟩,⟨15162385197023,12157665459056928801⟩,18,false,true,0,0⟩,
   ⟨⟨84440070,67706637778944⟩,⟨62396646902,50031545098999707⟩,19,false,true,0,0⟩,
   ⟨⟨14073345,11284439629824⟩,⟨1684709466340,1350851717672992089⟩,18,false,true,0,0⟩,
   ⟨⟨1563705,1253826625536⟩,⟨6932960768,5559060566555523⟩,18,false,true,0,0⟩]

private theorem fallOk0 : walkOK false ⟨6932960768,5559060566555523⟩ fall0 ⟨2,1594323⟩=true := by
  decide +kernel

def fall1 : List Hop :=
  [⟨⟨173745,139314069504⟩,⟨256776325,205891132094649⟩,18,false,true,0,0⟩,
   ⟨⟨12870,10319560704⟩,⟨28530703,22876792454961⟩,19,false,true,0,0⟩,
   ⟨⟨715,573308928⟩,⟨352231,282429536481⟩,18,false,true,0,0⟩,
   ⟨⟨9478078813,7599824371187712⟩,⟨4282299731956729845341389,3433683820292512484657849089281⟩,48,true,false,28,0⟩,
   ⟨⟨22032011571077997342,17665966045197965362987008⟩,⟨1958070293533026906878,1570042899082081611640534563⟩,49,false,true,0,0⟩,
   ⟨⟨33048017356616996013,26498949067796948044480512⟩,⟨72521121982704700255,58149737003040059690390169⟩,48,false,true,0,0⟩,
   ⟨⟨1679013227486511,1346286087882789617664⟩,⟨298440831204546094,239299329230617529590083⟩,48,false,true,0,0⟩,
   ⟨⟨62185675092093,49862447699362578432⟩,⟨11053364118686893,8862938119652501095929⟩,48,false,true,0,0⟩,
   ⟨⟨255908127951,205195258022068224⟩,⟨136461285415892,109418989131512359209⟩,48,false,true,0,0⟩,
   ⟨⟨26864211639784905,21540577406124633882624⟩,⟨72521121982706668223,58149737003040059690390169⟩,52,false,false,0,0⟩]

private theorem fallOk1 : walkOK false ⟨72521121982706668223,58149737003040059690390169⟩ fall1 ⟨6932960768,5559060566555523⟩=true := by
  decide +kernel

def fall2 : List Hop :=
  [⟨⟨241777904758064145,193865196655121704943616⟩,⟨5874210880599240126026,4710128697246244834921603689⟩,52,false,false,0,0⟩,
   ⟨⟨1450667428548384870,1163191179930730229661696⟩,⟨52867897925393161134080,42391158275216203514294433201⟩,53,false,false,0,0⟩,
   ⟨⟨528768277705886285115,423983185084751168711688192⟩,⟨5874210880599240126008,4710128697246244834921603689⟩,52,false,false,0,0⟩,
   ⟨⟨4758914499352976566035,3815848665762760518405193728⟩,⟨475811081328538450206644,381520424476945831628649898809⟩,52,false,false,0,0⟩,
   ⟨⟨62446476060509758499511270,50071566192138943522512952098816⟩,⟨346866278288504530200643366,278128389443693511257285776231761⟩,53,false,false,0,0⟩,
   ⟨⟨36850770424945,29548117155177824256⟩,⟨1056692,847288609443⟩,52,true,true,27,0⟩,
   ⟨⟨3013,2415919104⟩,⟨85591993,68630377364883⟩,28,false,false,0,0⟩,
   ⟨⟨81351,65229815808⟩,⟨770327923,617673396283947⟩,28,false,false,0,0⟩,
   ⟨⟨1464318,1174136684544⟩,⟨770327927,617673396283947⟩,29,false,false,0,0⟩,
   ⟨⟨6589431,5283615080448⟩,⟨1684707165332,1350851717672992089⟩,28,false,false,0,0⟩]

private theorem fallOk2 : walkOK false ⟨1684707165332,1350851717672992089⟩ fall2 ⟨72521121982706668223,58149737003040059690390169⟩=true := by
  decide +kernel

def fall3 : List Hop :=
  [⟨⟨39536586,31701690482688⟩,⟨20798853893,16677181699666569⟩,29,false,false,0,0⟩,
   ⟨⟨177914637,142657607172096⟩,⟨1684707165326,1350851717672992089⟩,28,false,false,0,0⟩,
   ⟨⟨1067487822,855945643032576⟩,⟨45487093463713,36472996377170786403⟩,29,false,false,0,0⟩,
   ⟨⟨14411085597,11555266180939776⟩,⟨409383841173409,328256967394537077627⟩,28,false,false,0,0⟩,
   ⟨⟨31517044200639,25271367137715290112⟩,⟨11053363711682039,8862938119652501095929⟩,28,false,false,0,0⟩,
   ⟨⟨7658641740755277,6140942214464815497216⟩,⟨5874210664300014446024,4710128697246244834921603689⟩,28,false,false,0,0⟩,
   ⟨⟨3013,2415919104⟩,⟨1,177147⟩,28,true,true,27,1⟩]

private theorem fallOk3 : walkOK false ⟨1,177147⟩ fall3 ⟨1684707165332,1350851717672992089⟩=true := by
  decide +kernel

def fallList := bill false fall0 ++ (bill false fall1 ++ (bill false fall2 ++ (bill false fall3)))

def rise0 : List Hop :=
  [⟨⟨3013,2415919104⟩,⟨1056692,847288609443⟩,28,true,false,0,0⟩,
   ⟨⟨12809854037,10271347716390912⟩,⟨187189687564,150094635296999121⟩,31,true,false,1,1⟩,
   ⟨⟨323883716886,259700248434180096⟩,⟨1228151540106226,984770902183611232881⟩,42,false,false,0,0⟩,
   ⟨⟨74047489,59373627899904⟩,⟨352231,282429536481⟩,41,true,true,10,0⟩,
   ⟨⟨5331422773,4274901208793088⟩,⟨62396604245,50031545098999707⟩,44,true,false,0,0⟩,
   ⟨⟨67084823587452997,53790705718937052512256⟩,⟨136461373482610,109418989131512359209⟩,66,true,false,0,0⟩,
   ⟨⟨4075403032937769643,3267785372425425940119552⟩,⟨895323071419393088,717897987691852588770249⟩,64,true,false,1,1⟩,
   ⟨⟨6716057244221178,5385144351531158470656⟩,⟨24173722928323613312,19383245667680019896796723⟩,50,false,true,0,0⟩,
   ⟨⟨373114291345621,299174686196175470592⟩,⟨9510230,7625597484987⟩,49,true,true,10,0⟩,
   ⟨⟨421723789,338151365148672⟩,⟨85592033,68630377364883⟩,34,true,false,0,0⟩]

private theorem riseOk0 : walkOK true ⟨85592033,68630377364883⟩ rise0 ⟨1,177147⟩=true := by
  decide +kernel

def rise1 : List Hop :=
  [⟨⟨12341254,9895604649984⟩,⟨187189776046,150094635296999121⟩,40,false,false,0,0⟩,
   ⟨⟨499820787,400771988324352⟩,⟨45487115578388,36472996377170786403⟩,39,false,false,0,0⟩,
   ⟨⟨6170627,4947802324992⟩,⟨2,1594323⟩,39,true,true,10,0⟩]

private theorem riseOk1 : walkOK true ⟨2,1594323⟩ rise1 ⟨85592033,68630377364883⟩=true := by
  decide +kernel

def riseList := bill true rise0 ++ (bill true rise1)

theorem fall (i : Inv P) (a : Stable P 27) (h : Pay P fallList)
    (t : ℕ) : F P (6*t) → F P t := by
  simp only [fallList,split_pay] at h
  obtain ⟨h0,⟨h1,⟨h2,h3⟩⟩⟩:=h
  have v0:=path i a (by simp) t fallOk0 h0
  have v1:=path i a (by simp) t fallOk1 h1
  have v2:=path i a (by simp) t fallOk2 h2
  have v3:=path i a (by simp) t fallOk3 h3
  have y:=to_two i (3*t)
  rw [show 2*(3*t)=6*t by omega,show 531441*(3*t)=1594323*t by omega] at y
  intro g
  exact (v3 (v2 (v1 (v0 (y.mp g)))))

theorem rise (i : Inv P) (a : Stable P 27) (d : Down P) (h : Pay P riseList)
    (t : ℕ) : F P t → F P (6*t) := by
  simp only [riseList,split_pay] at h
  obtain ⟨h0,h1⟩:=h
  have v0:=path i a (fun _ => d) t riseOk0 h0
  have v1:=path i a (fun _ => d) t riseOk1 h1
  have y:=to_two i (3*t)
  rw [show 2*(3*t)=6*t by omega,show 531441*(3*t)=1594323*t by omega] at y
  intro g
  exact y.mpr (v1 (v0 g))

def table := seeds ++ (fallList ++ riseList)
abbrev Pick := Row table
abbrev plan := paidAt Pick
noncomputable abbrev rank := Row314RelayArrows.rank plan

theorem size : table.length=38 := by decide +kernel

theorem separate : Separate 2048 table := by decide +kernel

theorem both (i : Inv P) (h : Pay P table) (u : ℕ) : AtE P u := by
  simp only [table,split_pay] at h
  have a:=start i h.1
  have d : Down P:=fall i a h.2.1
  exact ⟨rise i a d h.2.2 u,d u⟩

theorem enough : Enough Pick :=
  Row314RelayRegister.enough separate (fun _ i h => both i h)

theorem cover : Row314RelayArrows.Cover plan := Row314RelayPins.cover enough

theorem paid (i : Inv P) (v : Row314CriticalTransfer.Valid b)
    (off : ¬plan b s) (h : Below plan P b s) : Arrow P b s :=
  Row314RelayArrows.paid cover i v off h

theorem only (a : Active plan b s) :
    Row314RelayCenters.Ask b ∧ ∃ u, Pick u s ∧ b=price u := by
  have h:=Row314RelayArrows.selected cover a
  exact ⟨Row314RelayPins.subset enough h,h⟩

theorem budget (i : Inv P) (h : Pick u s) :
    Below plan P (price u) s ↔ Earlier Pick P u :=
  Row314RelayPins.budget enough i h

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Pick ReachesOne :=
  Row314RelayPins.open_steps_iff enough

#print axioms fall
#print axioms rise
#print axioms size
#print axioms separate
#print axioms both
#print axioms enough
#print axioms cover
#print axioms paid
#print axioms only
#print axioms budget
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayDirect38
