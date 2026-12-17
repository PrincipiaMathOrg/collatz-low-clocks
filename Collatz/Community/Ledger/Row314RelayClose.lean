import Collatz.Community.Ledger.Row314RelaySwitch

/-!
Compress the walks at t=20+2^24 z by ordinary contacts of intermediate
affine labels. A late forward link may use the jump already obtained
from the descending rule. All other links are charged in their direction.
-/
namespace CollatzConjecture.Row314RelayClose
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F)
open Row314RelayInterval (Contact contact)
open Row314RelaySwitch (Move down run safe stable decideBase)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 52000
set_option maxHeartbeats 16000000

structure Link where
  base : Form
  out : Form
  count : ℕ
  rev : Bool

def high (a : Form) : Form := ⟨1+177147*a.constant,177147*a.slope⟩

def Good (late : Bool) (a : Form) (e : Link) :=
  e.base.constant%2=1 ∧ e.base.constant%3≠0 ∧ e.base.slope%6=0 ∧
  e.base.constant%8192≠3349 ∧ e.base.slope%8192=0 ∧
  safe decideBase e.base.constant e.base.slope=true ∧
  run decideBase e.base.constant=(!late && e.rev) ∧
  Contact e.base (if e.rev then a else e.out) e.count 0 ∧
  Contact (high e.base) (if e.rev then e.out else a) e.count 0

instance (late : Bool) (a : Form) (e : Link) : Decidable (Good late a e) := by
  unfold Good
  infer_instance

def check (late : Bool) (b : Form) : List Link → Form → Bool
  | [], a => decide (a.constant=b.constant ∧ a.slope=b.slope)
  | e::es, a => decide (Good late a e) && check late b es e.out

def OnPath (late : Bool) (es : List Link) (e : Link) :=
  e∈es ∧ (late=true → e.rev=false)

def Given (P : ℕ → Prop) (x : ℕ) :=
  x%2=1 → x%3≠0 → Move (down x) (F P x) (P x)

variable {P : ℕ → Prop} {s : Bool} {a b : Form} {e : Link} {es : List Link}

theorem mark (p : Good s a e) (t : ℕ) :
    let x:=value e.base t
    x%2=1 ∧ x%3≠0 ∧ down x=(!s && e.rev) := by
  intro x
  obtain ⟨l,m,q,r,u,v,h,_,_⟩:=p
  have f : ∀ k, e.base.slope%k=0 → x%k=e.base.constant%k := by
    intro k p
    dsimp [x,value]
    rw [Nat.add_mod,Nat.mul_mod,p,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  rw [f 2 (by omega),f 3 (by omega),down,f _ u,if_neg r]
  change e.base.constant%2=1 ∧ e.base.constant%3≠0 ∧
    run decideBase (e.base.constant+e.base.slope*t)=(!s && e.rev)
  rw [stable _ _ _ v,h]
  exact ⟨l,m,rfl⟩

theorem one (i : Inv P) (t : ℕ) (p : Good s a e)
    (r : s=true → ∀ x, x%3≠0 → P x → F P x)
    (z : (s=true → e.rev=false) → Given P (value e.base t)) :
    P (value a t) → P (value e.out t) := by
  obtain ⟨l,m,d⟩:=mark p t
  obtain ⟨_,_,_,_,_,_,_,h,k⟩:=p
  have f:=contact i h t
  have w:=contact i k t
  have q : value (high e.base) t=1+177147*value e.base t := by
    simp only [value,high,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [q] at w
  cases c : e.rev with
  | false =>
    rw [c,if_neg (by decide : ¬false=true)] at f w
    have g:=z (fun _ => c) l m
    rw [d,c,Bool.and_false] at g
    exact fun a => f.mp (g (w.mpr a))
  | true =>
    rw [c,if_pos rfl] at f w
    have g : P (value e.base t) → F P (value e.base t) := by
      cases s
      · have a:=z (by simp) l m
        rw [d,c] at a
        exact a
      exact r rfl _ m
    exact fun a => w.mp (g (f.mpr a))

theorem walk (i : Inv P) (t : ℕ) (f : check s b es a=true)
    (r : s=true → ∀ x, x%3≠0 → P x → F P x)
    (z : ∀ x, OnPath s es x → Given P (value x.base t)) :
    P (value a t) → P (value b t) := by
  induction es generalizing a with
  | nil =>
    simp only [check,decide_eq_true_eq] at f
    have eq : value a t=value b t := by unfold value;rw [f.1,f.2]
    rw [eq]
    exact fun p => p
  | cons e es ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at f
    intro y
    have v:=one i t f.1 r (fun c => z e ⟨by simp,c⟩) y
    refine ih f.2 ?_ v
    rintro x ⟨m,p⟩
    exact z x ⟨List.mem_cons_of_mem _ m,p⟩

def back0 : List Link :=
  [⟨⟨2603221,2087354105856⟩,⟨62396298026,50031545098999707⟩,33,true⟩,
   ⟨⟨28434115243,22799473113563136⟩,⟨117410,94143178827⟩,48,false⟩,
   ⟨⟨111070741,89060441849856⟩,⟨256774850,205891132094649⟩,40,true⟩,
   ⟨⟨1213188680363,972777519512027136⟩,⟨28530539,22876792454961⟩,55,false⟩,
   ⟨⟨202198113421,162129586585337856⟩,⟨770324543,617673396283947⟩,54,false⟩,
   ⟨⟨1213188693133,972777519512027136⟩,⟨28530538,22876792454961⟩,55,true⟩,
   ⟨⟨155288152713899,124515522497539473408⟩,⟨187188859511,150094635296999121⟩,62,true⟩,
   ⟨⟨14217054997,11399736556781568⟩,⟨39137,31381059609⟩,47,false⟩,
   ⟨⟨191930572309,153896443516551168⟩,⟨20798797913,16677181699666569⟩,46,true⟩,
   ⟨⟨2096393664473771,1680959553716782891008⟩,⟨6932932640,5559060566555523⟩,61,false⟩]

private theorem backOk0 : check false ⟨6932932640,5559060566555523⟩ back0 ⟨2,1594323⟩=true := by
  decide +kernel

def back1 : List Link :=
  [⟨⟨111070933,89060441849856⟩,⟨13046,10460353203⟩,40,false⟩,
   ⟨⟨1184759659,949978046398464⟩,⟨6932950426,5559060566555523⟩,45,true⟩,
   ⟨⟨4969242176780357,3984496719921263149056⟩,⟨6932950427,5559060566555523⟩,67,true⟩,
   ⟨⟨301881462239406763,242058175735216736305152⟩,⟨136461263229182,109418989131512359209⟩,65,true⟩,
   ⟨⟨27638073325141,22161087866383368192⟩,⟨9510221,7625597484987⟩,50,false⟩,
   ⟨⟨2303172765013,1846757322198614016⟩,⟨409383787539986,328256967394537077627⟩,48,true⟩,
   ⟨⟨25156788387981995,20171514644601394692096⟩,⟨561568981538,450283905890997363⟩,63,false⟩,
   ⟨⟨7075346734118981,5673238493794142257152⟩,⟨1684706944609,1350851717672992089⟩,58,true⟩,
   ⟨⟨429827314097728171,344649238497994142121984⟩,⟨409383787539926,328256967394537077627⟩,56,true⟩,
   ⟨⟨39351865914709,31553580184752881664⟩,⟨6932950393,5559060566555523⟩,41,false⟩]

private theorem backOk1 : check false ⟨6932950393,5559060566555523⟩ back1 ⟨6932932640,5559060566555523⟩=true := by
  decide +kernel

def back2 : List Link :=
  [⟨⟨47982765931,38474110879137792⟩,⟨5054120833115,4052555153018976267⟩,44,true⟩,
   ⟨⟨201254307075455045,161372117156811157536768⟩,⟨5054120833121,4052555153018976267⟩,66,true⟩,
   ⟨⟨12226199154833894059,9803356117276277820358656⟩,⟨895322343223586861,717897987691852588770249⟩,64,true⟩,
   ⟨⟨1119341963638357,897524058588526411776⟩,⟨770327822,617673396283947⟩,49,false⟩,
   ⟨⟨603762921227299499,484116351470433472610304⟩,⟨15162362499365,12157665459056928801⟩,66,true⟩,
   ⟨⟨55276146352597,44322175732766736384⟩,⟨2310983480,1853020188851841⟩,51,false⟩,
   ⟨⟨3726931609017485,2988372539940947361792⟩,⟨15162362485150,12157665459056928801⟩,65,true⟩,
   ⟨⟨477047245954230955,382511685112441262309376⟩,⟨298440780794981030,239299329230617529590083⟩,72,true⟩,
   ⟨⟨43674979793173,35019990702432976896⟩,⟨85591981,68630377364883⟩,57,false⟩,
   ⟨⟨1943302018453,1558201490605080576⟩,⟨409383787113026,328256967394537077627⟩,43,true⟩]

private theorem backOk2 : check false ⟨409383787113026,328256967394537077627⟩ back2 ⟨6932950393,5559060566555523⟩=true := by
  decide +kernel

def back3 : List Link :=
  [⟨⟨21226040180222635,17019715481382426771456⟩,⟨15162362485670,12157665459056928801⟩,58,false⟩,
   ⟨⟨349399838357573,280159925619463815168⟩,⟨561568980986,450283905890997363⟩,60,false⟩,
   ⟨⟨3144598545233989,2521439330575174336512⟩,⟨62396553440,50031545098999707⟩,60,true⟩,
   ⟨⟨191034361622964907,153177439332441840943104⟩,⟨1228151361345248,984770902183611232881⟩,58,true⟩,
   ⟨⟨17489718166165,14023813415445725184⟩,⟨561568980962,450283905890997363⟩,43,false⟩,
   ⟨⟨83303413,66795331387392⟩,⟨1056692,847288609443⟩,38,false⟩,
   ⟨⟨3013,2415919104⟩,⟨1,177147⟩,28,false⟩]

private theorem backOk3 : check false ⟨1,177147⟩ back3 ⟨409383787113026,328256967394537077627⟩=true := by
  decide +kernel

def Backward (x : Link) :=
  OnPath false back0 x ∨
  OnPath false back1 x ∨
  OnPath false back2 x ∨
  OnPath false back3 x

theorem drop (i : Inv P) (t : ℕ)
    (z : ∀ x, Backward x → Given P (value x.base t)) :
    F P (6*t) → F P t := by
  have p0:=walk i t backOk0 (by simp) (fun x w => z x (Or.inl w))
  have p1:=walk i t backOk1 (by simp) (fun x w => z x (Or.inr (Or.inl w)))
  have p2:=walk i t backOk2 (by simp) (fun x w => z x (Or.inr (Or.inr (Or.inl w))))
  have p3:=walk i t backOk3 (by simp) (fun x w => z x (Or.inr (Or.inr (Or.inr w))))
  have y:=Row314RelayLattice.to_two i (3*t)
  rw [show 2*(3*t)=6*t by omega,show 531441*(3*t)=1594323*t by omega] at y
  intro g
  exact (p3 (p2 (p1 (p0 (y.mp g)))))

def out0 : List Link :=
  [⟨⟨3013,2415919104⟩,⟨1056692,847288609443⟩,28,true⟩,
   ⟨⟨888569821,712483534798848⟩,⟨85591988,68630377364883⟩,43,true⟩,
   ⟨⟨2303172946603,1846757322198614016⟩,⟨187189675273,150094635296999121⟩,48,true⟩,
   ⟨⟨210861781,169075682574336⟩,⟨352231,282429536481⟩,33,false⟩,
   ⟨⟨20728579668181,16620815899787526144⟩,⟨33160126436944130,26588814358957503287787⟩,48,true⟩,
   ⟨⟨226411366188985003,181543631801412552228864⟩,⟨561569652949,450283905890997363⟩,63,false⟩,
   ⟨⟨7279172009677,5836665117072162816⟩,⟨9510236,7625597484987⟩,56,false⟩,
   ⟨⟨1397600967605965,1120639702477855260672⟩,⟨136461419978729,109418989131512359209⟩,62,true⟩,
   ⟨⟨154563486209478852301,123933785976430968988237824⟩,⟨136461419978732,109418989131512359209⟩,74,true⟩,
   ⟨⟨43470980496415926955,34856377305871210027941888⟩,⟨11053375018277027,8862938119652501095929⟩,69,true⟩]

private theorem outOk0 : check true ⟨11053375018277027,8862938119652501095929⟩ out0 ⟨1,177147⟩=true := by
  decide +kernel

def out1 : List Link :=
  [⟨⟨3979887130409173,3191196652759205019648⟩,⟨9510232,7625597484987⟩,54,false⟩,
   ⟨⟨248742945741013,199449790797450313728⟩,⟨3684458340765298,2954312706550833698643⟩,50,true⟩,
   ⟨⟨2716936282013837995,2178523581616950626746368⟩,⟨45487140009452,36472996377170786403⟩,65,false⟩,
   ⟨⟨44723230979651653,35860470479291368341504⟩,⟨1684708889240,1350851717672992089⟩,67,false⟩,
   ⟨⟨8954746046676565,7180192468708211294208⟩,⟨11053375022296010,8862938119652501095929⟩,52,true⟩,
   ⟨⟨97809706152499227307,78426848938210222562869248⟩,⟨2685970130417930537,2153693963075557766310747⟩,67,false⟩,
   ⟨⟨1048200726085597,840479776858391445504⟩,⟨561569629747,450283905890997363⟩,60,false⟩,
   ⟨⟨134169692938958917,107581411437874105024512⟩,⟨1228152780255140,984770902183611232881⟩,67,true⟩,
   ⟨⟨8150808846041754283,6535570744850851880239104⟩,⟨3684458340765409,2954312706550833698643⟩,65,true⟩,
   ⟨⟨746228837223061,598349372392350941184⟩,⟨15162380003152,12157665459056928801⟩,50,false⟩]

private theorem outOk1 : check true ⟨15162380003152,12157665459056928801⟩ out1 ⟨11053375018277027,8862938119652501095929⟩=true := by
  decide +kernel

def out2 : List Link :=
  [⟨⟨3554283061,2849934139195392⟩,⟨2,1594323⟩,45,false⟩]

private theorem outOk2 : check true ⟨2,1594323⟩ out2 ⟨15162380003152,12157665459056928801⟩=true := by
  decide +kernel

def Forward (x : Link) :=
  OnPath true out0 x ∨
  OnPath true out1 x ∨
  OnPath true out2 x

theorem rise (i : Inv P) (t : ℕ)
    (r : ∀ x, x%3≠0 → P x → F P x)
    (z : ∀ x, Forward x → Given P (value x.base t)) :
    F P t → F P (6*t) := by
  have p0:=walk i t outOk0 (fun _ => r) (fun x w => z x (Or.inl w))
  have p1:=walk i t outOk1 (fun _ => r) (fun x w => z x (Or.inr (Or.inl w)))
  have p2:=walk i t outOk2 (fun _ => r) (fun x w => z x (Or.inr (Or.inr w)))
  have y:=Row314RelayLattice.to_two i (3*t)
  rw [show 2*(3*t)=6*t by omega,show 531441*(3*t)=1594323*t by omega] at y
  intro g
  exact y.mpr (p2 (p1 (p0 g)))

#print axioms mark
#print axioms one
#print axioms walk
#print axioms drop
#print axioms rise
end CollatzConjecture.Row314RelayClose
