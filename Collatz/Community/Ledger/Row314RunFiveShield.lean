import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid

namespace CollatzConjecture.Row314RunFiveShield
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 90000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2048

abbrev buyer (j : ℕ) := 17809373526418+79164837199872*j
private def tube : Ray := (17809373526418,79164837199872)
private theorem tubeHit (j : ℕ) : In tube (buyer j) := by
  unfold In tube buyer; simp
private def exclusions : List Ray := [
  ⟨29401888403396530,57711166318706688⟩,
  ⟨106350110161672114,173133498956120064⟩,
  ⟨64947128053414834,692533995824480256⟩,
  ⟨45690328262021554,153896443516551168⟩,
  ⟨695046083961107890,2077601987473440768⟩,
  ⟨2302840614890973106,3116402981210161152⟩
]

private def safe (f : Form) : Bool :=
  exclusions.all fun r => disjoint f.constant f.slope r

private theorem misses {r : Ray} (mem : r∈exclusions) (f : Form) (ok : safe f=true)
    (u : ℕ) : ¬In r (value f u) :=
  disjoint_sound (List.all_eq_true.mp ok r mem) u

private theorem cheap_safe {r : Ray} (mem : r∈exclusions) {c : ℕ} (pay : CheapSix c) :
    ¬In r c := by
  rcases pay with donor | ⟨_,b,carry⟩ | image
  · obtain ⟨_,rs,reg,a,used,n,hit⟩ := donor
    have ok : rs.all (fun q => safe q.gate.form)=true := by cases reg <;> decide +kernel
    rw [hit]
    exact misses mem _ (List.all_eq_true.mp ok a used) n
  · obtain ⟨f,gs,reg,g,used,n,_,hit⟩ := carry
    have ok : gs.all (fun g => safe g.form)=true := by cases reg <;> decide +kernel
    rw [hit]
    exact misses mem _ (List.all_eq_true.mp ok g used) n
  · cases image with
    | ray0 n _ => exact misses mem ⟨123919282,63700992⟩ (by decide +kernel) n
    | ray1 n _ => exact misses mem ⟨146867122,75497472⟩ (by decide +kernel) n
    | ray2 n _ => exact misses mem ⟨363106738,339738624⟩ (by decide +kernel) n
    | ray3 n _ => exact misses mem ⟨610846642,362797056⟩ (by decide +kernel) n
    | ray4 n _ => exact misses mem ⟨1601921458,1207959552⟩ (by decide +kernel) n
    | ray5 n _ => exact misses mem ⟨2316852658,1811939328⟩ (by decide +kernel) n
    | ray6 n _ => exact misses mem ⟨3604323250,2717908992⟩ (by decide +kernel) n
    | ray7 n _ => exact misses mem ⟨3672876466,2717908992⟩ (by decide +kernel) n
    | ray8 n _ => exact misses mem ⟨4593941938,3623878656⟩ (by decide +kernel) n
    | ray9 n _ => exact misses mem ⟨6107508658,3057647616⟩ (by decide +kernel) n
    | ray10 n _ => exact misses mem ⟨6436764082,4831838208⟩ (by decide +kernel) n
    | ray11 n _ => exact misses mem ⟨7422300082,5804752896⟩ (by decide +kernel) n
    | ray12 n _ => exact misses mem ⟨10042519474,6879707136⟩ (by decide +kernel) n
    | ray13 n _ => exact misses mem ⟨14119604146,9663676416⟩ (by decide +kernel) n

private theorem no_direct {c : ℕ} (named : Row314RepriceLower.DirectImages c) : ¬In tube c := by
  cases named with
  | ray0 n => exact disjoint_sound (a:=169400530) (d:=143327232) (by decide +kernel) n
  | ray1 n => exact disjoint_sound (a:=217176274) (d:=143327232) (by decide +kernel) n
  | ray2 n => exact disjoint_sound (a:=301156498) (d:=254803968) (by decide +kernel) n
  | ray3 n => exact disjoint_sound (a:=386091154) (d:=254803968) (by decide +kernel) n
  | ray4 n => exact disjoint_sound (a:=5086988434) (d:=4831838208) (by decide +kernel) n
  | ray5 n => exact disjoint_sound (a:=5144340754) (d:=2579890176) (by decide +kernel) n
  | ray6 n => exact disjoint_sound (a:=23149533394) (d:=11609505792) (by decide +kernel) n
  | ray7 n => exact disjoint_sound (a:=41154726034) (d:=20639121408) (by decide +kernel) n
  | ray8 n => exact disjoint_sound (a:=94931992018) (d:=77309411328) (by decide +kernel) n
  | ray9 n => exact disjoint_sound (a:=136744552594) (d:=77309411328) (by decide +kernel) n
  | ray10 n => exact disjoint_sound (a:=154156157074) (d:=77309411328) (by decide +kernel) n
  | ray11 n => exact disjoint_sound (a:=161728380370) (d:=154618822656) (by decide +kernel) n
  | ray12 n => exact disjoint_sound (a:=173067324562) (d:=97844723712) (by decide +kernel) n
  | ray13 n => exact disjoint_sound (a:=200822465746) (d:=173946175488) (by decide +kernel) n
  | ray14 n => exact disjoint_sound (a:=280554874066) (d:=173946175488) (by decide +kernel) n
  | ray15 n => exact disjoint_sound (a:=357017716882) (d:=309237645312) (by decide +kernel) n
  | ray16 n => exact disjoint_sound (a:=498764220562) (d:=309237645312) (by decide +kernel) n
  | ray17 n => exact disjoint_sound (a:=1112012375698) (d:=660451885056) (by decide +kernel) n
  | ray18 n => exact disjoint_sound (a:=1387729143442) (d:=1174136684544) (by decide +kernel) n
  | ray19 n => exact disjoint_sound (a:=1451960903314) (d:=1391569403904) (by decide +kernel) n
  | ray20 n => exact disjoint_sound (a:=1471344879250) (d:=1391569403904) (by decide +kernel) n
  | ray21 n => exact disjoint_sound (a:=1625963701906) (d:=1391569403904) (by decide +kernel) n
  | ray22 n => exact disjoint_sound (a:=1761198548626) (d:=1391569403904) (by decide +kernel) n
  | ray23 n => exact disjoint_sound (a:=1779108038290) (d:=1174136684544) (by decide +kernel) n
  | ray24 n => exact disjoint_sound (a:=1779342873490) (d:=1391569403904) (by decide +kernel) n
  | ray25 n => exact disjoint_sound (a:=2089820169874) (d:=1391569403904) (by decide +kernel) n
  | ray26 n => exact disjoint_sound (a:=2225055016594) (d:=1391569403904) (by decide +kernel) n
  | ray27 n => exact disjoint_sound (a:=2379673839250) (d:=1391569403904) (by decide +kernel) n
  | ray28 n => exact disjoint_sound (a:=2399057815186) (d:=1391569403904) (by decide +kernel) n
  | ray29 n => exact disjoint_sound (a:=5004055690642) (d:=2972033482752) (by decide +kernel) n
  | ray30 n => exact disjoint_sound (a:=6005282197906) (d:=4696546738176) (by decide +kernel) n
  | ray31 n => exact disjoint_sound (a:=6244781145490) (d:=5283615080448) (by decide +kernel) n
  | ray32 n => exact disjoint_sound (a:=6728384849554) (d:=4174708211712) (by decide +kernel) n
  | ray33 n => exact disjoint_sound (a:=7346860140178) (d:=4174708211712) (by decide +kernel) n
  | ray34 n => exact disjoint_sound (a:=7482094986898) (d:=4174708211712) (by decide +kernel) n
  | ray35 n => exact disjoint_sound (a:=8005986172306) (d:=5283615080448) (by decide +kernel) n
  | ray36 n => exact disjoint_sound (a:=8100570277522) (d:=4174708211712) (by decide +kernel) n
  | ray37 n => exact disjoint_sound (a:=8896099005586) (d:=5283615080448) (by decide +kernel) n
  | ray38 n => exact disjoint_sound (a:=11101833147538) (d:=9393093476352) (by decide +kernel) n
  | ray39 n => exact disjoint_sound (a:=14232864306322) (d:=9393093476352) (by decide +kernel) n
  | ray40 n => exact disjoint_sound (a:=27023769890578) (d:=21134460321792) (by decide +kernel) n
  | ray41 n => exact disjoint_sound (a:=189640977565330) (d:=95105071448064) (by decide +kernel) n
  | ray42 n => exact disjoint_sound (a:=853384399043986) (d:=427972821516288) (by decide +kernel) n
  | ray43 n => exact disjoint_sound (a:=1517127820522642) (d:=760840571584512) (by decide +kernel) n

private theorem no_inside {a c : ℕ} (inside : Row314ConditionalInterior.Transition a c) :
    ¬In tube c := by
  obtain ⟨_,f,rs,reg,r,mem,n,_,eq⟩ := inside
  have ok : rs.all (fun x => disjoint x.gate.form.constant x.gate.form.slope tube)=true := by
    cases reg <;> decide +kernel
  rw [eq]
  exact disjoint_sound (List.all_eq_true.mp ok r mem) n

private def allowed (f g : Form) : Prop :=
  disjoint g.constant g.slope tube=true ∨
  (f=⟨5240242,3359232⟩ ∧ g=⟨3820136338,2448880128⟩) ∨
  (f=⟨1152946,1119744⟩ ∧ g=⟨1120663954,1088391168⟩) ∨
  (f=⟨13078450,10077696⟩ ∧ g=⟨9534189970,7346640384⟩) ∨
  (f=⟨13184434,10077696⟩ ∧ g=⟨21625767442,16529940864⟩) ∨
  (f=⟨2056114,1119744⟩ ∧ g=⟨15176431954,8264970432⟩) ∨
  (f=⟨34187698,30233088⟩ ∧ g=⟨6230707858,5509980288⟩) ∨
  (f=⟨150115762,90699264⟩ ∧ g=⟨492454744210,297538935552⟩)

private instance (f g : Form) : Decidable (allowed f g) := by
  unfold allowed
  infer_instance

private theorem single {a s n : ℕ} {r target : Ray}
    (cover : pull a s target [r]=true) (on : In target (a+s*n)) : In r n := by
  obtain ⟨p,mem,mp⟩ := pull_sound cover on
  have eq : p=r := List.mem_singleton.mp mem
  simpa only [eq] using mp

private theorem locate_edge {a c : ℕ} (paid : CheapSix a) (carry : Row314CarrySix.Edge a c)
    (j : ℕ) (site : c=buyer j) : j%59049=32055 := by
  obtain ⟨f,gs,reg,g,mem,u,src,dst⟩ := carry
  have ok : gs.all (fun x => decide (allowed f x.form))=true := by
    cases reg <;> decide +kernel
  have good := of_decide_eq_true (List.all_eq_true.mp ok g mem)
  have hit : In tube (value g.form u) := by rw [← dst, site]; exact tubeHit j
  rcases good with off | ⟨fp,gp⟩ | ⟨fp,gp⟩ | ⟨fp,gp⟩ | ⟨fp,gp⟩ | ⟨fp,gp⟩ | ⟨fp,gp⟩ | ⟨fp,gp⟩
  · exact False.elim (disjoint_sound off u hit)
  · rw [gp] at hit
    have h := single (a:=3820136338) (s:=2448880128) (n:=u) (r:=(8752562609,17179869184)) (target:=tube)
      (by decide +kernel) hit
    have rem : u%17179869184=8752562609 := h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, u=8752562609+17179869184*k :=
      ⟨u/17179869184,by rw [←rem,Nat.mod_add_div]⟩
    rw [fp] at src
    have inBad : In (29401888403396530,57711166318706688) a := by
      rw [src]; change (5240242+3359232*(8752562609+17179869184*k))%57711166318706688=29401888403396530%57711166318706688
      omega
    exact False.elim (cheap_safe (r:=(29401888403396530,57711166318706688)) (by decide +kernel) paid inBad)
  · have site' : buyer j=value ⟨1120663954,1088391168⟩ u := site.symm.trans (dst.trans (congrArg (fun z => value z u) gp))
    have hh : In (1120663954,1088391168) (buyer j) := by rw [site']; unfold In value; simp
    have p := single (a:=17809373526418) (s:=79164837199872) (n:=j) (r:=(32055,59049)) (target:=(1120663954,1088391168))
      (by decide +kernel) hh
    exact p
  · rw [gp] at hit
    have h := single (a:=9534189970) (s:=7346640384) (n:=u) (r:=(10553018284,17179869184)) (target:=tube)
      (by decide +kernel) hit
    have rem : u%17179869184=10553018284 := h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, u=10553018284+17179869184*k :=
      ⟨u/17179869184,by rw [←rem,Nat.mod_add_div]⟩
    rw [fp] at src
    have inBad : In (106350110161672114,173133498956120064) a := by
      rw [src]; change (13078450+10077696*(10553018284+17179869184*k))%173133498956120064=106350110161672114%173133498956120064
      omega
    exact False.elim (cheap_safe (r:=(106350110161672114,173133498956120064)) (by decide +kernel) paid inBad)
  · rw [gp] at hit
    have h := single (a:=21625767442) (s:=16529940864) (n:=u) (r:=(6444640525,68719476736)) (target:=tube)
      (by decide +kernel) hit
    have rem : u%68719476736=6444640525 := h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, u=6444640525+68719476736*k :=
      ⟨u/68719476736,by rw [←rem,Nat.mod_add_div]⟩
    rw [fp] at src
    have inBad : In (64947128053414834,692533995824480256) a := by
      rw [src]; change (13184434+10077696*(6444640525+68719476736*k))%692533995824480256=64947128053414834%692533995824480256
      omega
    exact False.elim (cheap_safe (r:=(64947128053414834,692533995824480256)) (by decide +kernel) paid inBad)
  · rw [gp] at hit
    have h := single (a:=15176431954) (s:=8264970432) (n:=u) (r:=(40804262635,137438953472)) (target:=tube)
      (by decide +kernel) hit
    have rem : u%137438953472=40804262635 := h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, u=40804262635+137438953472*k :=
      ⟨u/137438953472,by rw [←rem,Nat.mod_add_div]⟩
    rw [fp] at src
    have inBad : In (45690328262021554,153896443516551168) a := by
      rw [src]; change (2056114+1119744*(40804262635+137438953472*k))%153896443516551168=45690328262021554%153896443516551168
      omega
    exact False.elim (cheap_safe (r:=(45690328262021554,153896443516551168)) (by decide +kernel) paid inBad)
  · rw [gp] at hit
    have h := single (a:=6230707858) (s:=5509980288) (n:=u) (r:=(22989582934,68719476736)) (target:=tube)
      (by decide +kernel) hit
    have rem : u%68719476736=22989582934 := h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, u=22989582934+68719476736*k :=
      ⟨u/68719476736,by rw [←rem,Nat.mod_add_div]⟩
    rw [fp] at src
    have inBad : In (695046083961107890,2077601987473440768) a := by
      rw [src]; change (34187698+30233088*(22989582934+68719476736*k))%2077601987473440768=695046083961107890%2077601987473440768
      omega
    exact False.elim (cheap_safe (r:=(695046083961107890,2077601987473440768)) (by decide +kernel) paid inBad)
  · rw [gp] at hit
    have h := single (a:=492454744210) (s:=297538935552) (n:=u) (r:=(25389848971,34359738368)) (target:=tube)
      (by decide +kernel) hit
    have rem : u%34359738368=25389848971 := h
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, u=25389848971+34359738368*k :=
      ⟨u/34359738368,by rw [←rem,Nat.mod_add_div]⟩
    rw [fp] at src
    have inBad : In (2302840614890973106,3116402981210161152) a := by
      rw [src]; change (150115762+90699264*(25389848971+34359738368*k))%3116402981210161152=2302840614890973106%3116402981210161152
      omega
    exact False.elim (cheap_safe (r:=(2302840614890973106,3116402981210161152)) (by decide +kernel) paid inBad)

/-- The original Shield on this entire physical tube can only occur on the displayed ternary phase. -/
theorem locate {c : ℕ} (held : Shield c) (j : ℕ) (site : c=buyer j) :
    j%59049=32055 := by
  cases held with
  | seed _ route =>
    rcases route with direct | ⟨a,cheap,edge⟩
    · exact False.elim (no_direct direct (by rw [site]; exact tubeHit j))
    · exact locate_edge cheap edge j site
  | next _ tr => exact False.elim (no_inside tr (by rw [site]; exact tubeHit j))

#print axioms locate
end CollatzConjecture.Row314RunFiveShield
