import Collatz.Community.Ledger.TriplingLowerFirstSmallGap
import Collatz.Community.Ledger.TriplingLowerFirstShortNativeAxis

/-! The height-one normalized gap on the short cofactor of dyadic valuation two. -/

namespace CollatzConjecture.TriplingLowerFirstTwoHeightOne
open Function TriplingAffineRoute
open private paid reachesInterval from Collatz.Community.Ledger.TriplingLowerFirstWidthFour
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private three from Collatz.Community.Ledger.TriplingLowerFirstShortNativeAxis

private def ternary := 4077314409216530908939555
private def dyad (r : ℕ) : ℕ :=
  if r%16=5 then 128 else if r%16=11 then (if r%64=43 then 128 else 64) else 16
private def stride (r : ℕ) := 3^53*dyad r
private def digits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,v => (v%8)::digits n (v/8)
private def route : ℕ → ℕ × List ℕ
  | 1 => (197909771086016729876906785,digits 79 94652481758020099137696522666489391596975247090509880532278891251864201)
  | 3 => (4077314409216530908939555,digits 209 238687851054951894743053607977553239063027745390317779662161877208453511846449303317446668442475807705907120946508569822833338234863507647426983999109487553787845157587040829188408467104841)
  | 7 => (236676262421376769670500231,digits 79 94652481758020099137696522666489391596975247090509880532278891246260809)
  | 9 => (42843805744576570702533001,digits 298 56602985478821276394893548383912493220246859223371686471524087080387436983591273857456453459632908474015163776752089453959631237606720057941690165247026006551170246139366031655850822751080743823712529708422294307727399703793016984572695353917993377095791081917346062985)
  | 11 => (1089539071799297645129556043,digits 143 199498347209303278497355845365976661454946897092374707580913515126569364024470235561849571877370429476254721467897535362000032841)
  | 13 => (275442753756736809464093677,digits 168 22446107025573544251519015063925750362088770215149749707044504793547952882618253270435510663287157227763774967853077205572929043093977769070262202668169)
  | 15 => (81610297079936610496126447,digits 79 94652481758020099137696522666489391596975247090509880532278891246363209)
  | 27 => (779407141116417326780808475,digits 182 98719022691690709199956959254213065909689780554677308143965930398518977985120588440745535463298670745656767181242795961240370363409622192853711485838793564907672649)
  | 43 => (1709802933165058281827051179,digits 186 404353116945165144883023705105256717966089341151958254157684450912333733827053930253293713257671355374210118374370492257240557008525812501928794912740557143441896969289)
  | 59 => (159143279750656690083313339,digits 310 3889727543800004523920713147364764974508511766578213085088682470400111288556050456724545882199389196276230970507681508062716537574519168619238055000391315760474911939565343013609236222077275446035973977592696210533531455301144570998451538743204925833503888022955853938177939379273)
  | 107 => (469275210433537008432060907,digits 147 817145351142570897149900575531244758860109177503260895214593923414129150864706291529448911819816636592591014627802406536829542405193)
  | 117 => (1981168372512578560382205301,digits 85 24812580177974420868352317237884195070797479173294622122253717668536877655177)
  | _ => (0,[])

private def parentForm (a s : ℕ) : Form :=
  ((2^65*a-(509*3^35+787*2^51))/3^39, 2^65*s/3^39)

private def valid (H : ℕ) : Bool :=
  let a := (route H).1
  let s := stride H
  let b := parentForm a s
  decide (a<s ∧ a%(3^53)=ternary ∧ a%(dyad H)=H ∧
    3^39*b.1+509*3^35+787*2^51=2^65*a ∧ 3^39*b.2=2^65*s) &&
    reachesInterval b (18*a+2,18*s) (route H).2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem finite_checks {r : ℕ} (low : r<dyad r) (odd : r%2=1)
    (classes : r%16≠5 ∨ r=117) : valid r=true := by
  have cut : r=1 ∨ r=3 ∨ r=7 ∨ r=9 ∨ r=11 ∨ r=13 ∨ r=15 ∨ r=27 ∨ r=43 ∨ r=59 ∨ r=107 ∨ r=117 := by
    dsimp only [dyad] at low
    split at low <;> (try split at low) <;> (try split at low) <;> omega
  rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem finite_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {H Z B : ℕ} (check : valid H=true) (zt : Z ≡ ternary [MOD 3^53])
    (zd : Z%(dyad H)=H) (par : 3^39*B+509*3^35+787*2^51=2^65*Z)
    (below : TriplingAgreementBelowWith W P B) : P (18*Z+2)↔P 1 := by
  let a := (route H).1
  let s := stride H
  let b := parentForm a s
  have info : (a<s ∧ a%(3^53)=ternary ∧ a%(dyad H)=H ∧
       3^39*b.1+509*3^35+787*2^51=2^65*a ∧ 3^39*b.2=2^65*s) ∧
       reachesInterval b (18*a+2,18*s) (route H).2=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq,a,s,b] using check
  obtain ⟨⟨small,at3,at2,base,step⟩,word⟩:=info
  have rt : Z ≡ a [MOD 3^53] := zt.trans (by
    change ternary%(3^53)=a%(3^53)
    rw [at3];decide)
  have rb : Z ≡ a [MOD dyad H] := zd.trans at2.symm
  have both : Z ≡ a [MOD s] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (by dsimp only [dyad];split_ifs <;> decide)).mp ⟨rt,rb⟩
  have rem : Z%s=a := (show Z%s=a%s from both).trans (Nat.mod_eq_of_lt small)
  let n:=Z/s
  have rep : Z=a+s*n := by
    have h:=Nat.mod_add_div Z s
    rw [rem] at h
    exact h.symm
  have beq : B=value b n := by
    rw [rep] at par
    dsimp only [value]
    nlinarith only [par,base,congrArg (fun x : ℕ=>x*n) step]
  have xe : 18*Z+2=value (18*a+2,18*s) n := by rw [rep];dsimp only [value];ring
  rw [xe]
  rw [beq] at below
  exact paid hp hw (b:=b) (x:=(18*a+2,18*s)) (route H).2 word n below

private theorem coordinates {k v c q B : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=32*q+4) :
    q ≡ ternary [MOD 3^53] ∧ 3^39*B+509*3^35+787*2^51=2^65*q := by
  have qv : 16384*q=3^35*v+787 := by linarith only [cv,gap]
  refine ⟨?_,by linarith only [parent,qv]⟩
  apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime (3^53) 16384)
  rw [qv,physical]
  calc
    3^35*(935833603+1549681956*k)+787 ≡ 3^35*935833603+787 [MOD 3^53] := by
      rw [Nat.mul_add,show 3^35*(1549681956*k)=(3^53)*(4*k) by ring]
      apply Nat.ModEq.add_right 787
      simp [Nat.ModEq]
    _ ≡ 16384*ternary [MOD 3^53] := by decide

private theorem cheap_classes {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {q B : ℕ} (qt : q ≡ ternary [MOD 3^53])
    (coord : 3^39*B+509*3^35+787*2^51=2^65*q) (odd : q%2=1)
    (classes : q%16≠5 ∨ q%128=117) (below : TriplingAgreementBelowWith W P B) :
    P (18*q+2)↔P 1 := by
  let r:=q%dyad q
  have same : dyad r=dyad q := by
    clear * -q r
    dsimp only [r,dyad]
    split_ifs <;> omega
  have small : r<dyad r := by
    rw [same]
    exact Nat.mod_lt _ (by dsimp only [dyad];split_ifs <;> decide)
  have app : r%2=1 ∧ (r%16≠5 ∨ r=117) := by
    clear * -q r odd classes
    dsimp only [r,dyad]
    split <;> (try split) <;> (try split) <;> omega
  exact finite_paid hp hw (finite_checks small app.1 app.2) qt (by rw [same]) coord below

private theorem native {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=32*q+4) (odd : Odd q)
    (below : TriplingAgreementBelowWith W P B) :
    ((P B↔P (9*B-1)) ↔ (P (3*q)↔P 1)) ∧ (P (18*q+2)↔P (3*q)) ∧
      (P ((3*q-1)/2)↔P 1) := by
  have modq:=Nat.odd_iff.mp odd
  have cr : c%64=36 := by clear * -gap modq;omega
  let j:=c/64
  have cc : c=36+64*j := by rw [←cr];exact (Nat.mod_add_div _ _).symm
  have qq : q=91+162*j := by clear * -cc gap;omega
  have h:=TriplingLowerFirstSmallGap.transfer hp hw physical parent cv below
  dsimp only at h
  have a:=link hp (647,1152) (273,486) 7 1 (by decide +kernel) j
  have b:=link hp (1640,2916) (273,486) 2 1 (by decide +kernel) j
  have d:=link hp (643,1152) (136,243) 7 0 (by decide +kernel) j
  have ac : value (647,1152) j=18*c-1 := by unfold value;clear * -cc;omega
  have aq : value (273,486) j=3*q := by unfold value;clear * -qq;omega
  have bq : value (1640,2916) j=18*q+2 := by unfold value;clear * -qq;omega
  have dc : value (643,1152) j=18*c-5 := by unfold value;clear * -cc;omega
  have dq : value (136,243) j=(3*q-1)/2 := by unfold value;clear * -qq;omega
  rw [ac,aq] at a
  rw [bq,aq] at b
  rw [dc,dq] at d
  refine ⟨h.2.2.2.2.2.trans ?_,b,d.symm.trans h.2.2.1⟩
  exact ⟨fun f=>a.symm.trans (f.symm.trans h.2.2.1),fun f=>h.2.2.1.trans (a.trans f).symm⟩

private theorem affordable {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {Y : ℕ}
    (four : 4∣Y) (trit : Y%4782969=2171881) (short : ¬2^40∣Y)
    (edge : Y%1099511627776≠1099511627768) : W Y≤Y := by
  have e : Y%4=0 := Nat.mod_eq_zero_of_dvd four
  have zero : Y%1099511627776≠0 := fun h=>short (Nat.dvd_of_mod_eq_zero h)
  have d4 {m r : ℕ} (md : 4∣m) (non : r%4≠0) : Y%m≠r := by
    intro eqn
    have h:=Nat.mod_mod_of_dvd Y md
    rw [eqn,e] at h
    exact non h
  apply hw.2.2 _ _ (Or.inl (d4 (by decide) (by decide))) (d4 (by decide) (by decide))
  simp [extendedTriplingWeight,trit,zero,edge,show Y%16≠1 by exact d4 (by decide) (by decide),show Y%8192≠2031 by exact d4 (by decide) (by decide),
    show Y%1099511627776≠1099511627759 by exact d4 (by decide) (by decide),show Y%1099511627776≠1099511627775 by exact d4 (by decide) (by decide)]

private theorem phase {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {Y J u : ℕ} (fac : Y=2^J*u) (odd : Odd u) (prior : P (2*Y-1)↔P 1) :
    ((3^J*u)%4=3 → (P (4*Y-1)↔P (27*Y-1))) ∧
    ((3^J*u)%4≠3 → (P (4*Y-1)↔P 1)) := by
  have up := odd.pos
  have yp : 0<Y := by rw [fac];positivity
  have middle : P (4*Y-1)↔P (9*Y-1) := label hp (adaptive_odd_shift 2 Y yp)
  obtain ⟨_,lo,hi⟩:=three hp fac up
  have last : P (27*Y-1)↔P (27*(3^J*u)-1) := by
    rw [show 27*Y=2^J*(27*u) by rw [fac];ring,show 27*(3^J*u)=3^J*(27*u) by ring]
    exact label hp (adaptive_odd_shift J (27*u) (by positivity))
  refine ⟨?_,?_⟩
  · intro h
    have div : (9*(3^J*u))%4=3 := by rw [Nat.mul_mod,h]
    have adj:=adaptive_free_phase hp div
    rw [show 3*(9*(3^J*u))=27*(3^J*u) by ring] at adj
    exact middle.trans (hi.trans (adj.trans last.symm))
  · intro h
    have o:=Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul odd : Odd (3^J*u))
    have one : (3^J*u)%4=1 := by clear * -o h;omega
    have div : (3*(3^J*u))%4=3 := by rw [Nat.mul_mod,one]
    have adj:=adaptive_free_phase hp div
    rw [show 3*(3*(3^J*u))=9*(3^J*u) by ring] at adj
    exact middle.trans (hi.trans (adj.symm.trans (lo.symm.trans prior)))

/-- On the height-one gap at cofactor valuation two the sole remaining comparison
can be taken at the grade 27 of the indicated highly even input. -/
theorem reduced {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=32*q+4) (odd : Odd q)
    (below : TriplingAgreementBelowWith W P B) :
    (P B↔P (9*B-1)) ↔ ∀ Y J u : ℕ, 3*q+1=4*Y → Y=2^J*u → Odd u →
      2^40∣Y → (3^J*u)%4=3 → (P (27*Y-1)↔P 1) := by
  obtain ⟨answer,href,paidlo⟩:=native hp hw physical parent cv gap odd below
  obtain ⟨qt,coord⟩:=coordinates physical parent cv gap
  have oq:=Nat.odd_iff.mp odd
  constructor
  · intro f Y J u ys fac ou _ sign
    have pos:=odd.pos
    have prior : P (2*Y-1)↔P 1 := by
      rw [show 2*Y-1=(3*q-1)/2 by clear * -ys pos;omega]
      exact paidlo
    have mid:=answer.mp f
    rw [show 3*q=4*Y-1 by clear * -ys;omega] at mid
    exact ((phase hp fac ou prior).1 sign).symm.trans mid
  · intro finish
    apply answer.mpr
    by_cases finite : q%16≠5 ∨ q%128=117
    · exact href.symm.trans (cheap_classes hp hw qt coord oq finite below)
    push Not at finite
    let Y:=(3*q+1)/4
    have ys : 3*q+1=4*Y := by dsimp only [Y];clear * -finite;omega
    have four : 4∣Y := by clear * -ys finite;omega
    have yp : 0<Y := by clear * -ys;omega
    have inp : 3*q=4*Y-1 := by clear * -ys;omega
    rw [inp]
    by_cases deep : 2^40∣Y
    · obtain ⟨J,u,ou,fac⟩:=Nat.exists_eq_two_pow_mul_odd yp.ne'
      have prior : P (2*Y-1)↔P 1 := by
        rw [show 2*Y-1=(3*q-1)/2 by clear * -ys;omega]
        exact paidlo
      obtain ⟨hard,easy⟩:=phase hp fac ou prior
      by_cases sign : (3^J*u)%4=3
      · exact (hard sign).trans (finish Y J u ys fac ou deep sign)
      · exact easy sign
    · have qmod : q%4782969=4490164 := Nat.ModEq.of_dvd (by decide : 4782969∣3^53) qt
      have yt : Y%4782969=2171881 := by
        change Y ≡ 2171881 [MOD 4782969]
        apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4782969 4)
        rw [←ys]
        exact ((Nat.ModEq.mul_left 3 (show q ≡ 4490164 [MOD 4782969] from qmod)).add_right 1).trans
          (by decide : 3*4490164+1 ≡ 4*2171881 [MOD 4782969])
      have un : Y%1099511627776≠1099511627768  := by
        intro hh
        have yy : Y%32=24 := Nat.ModEq.of_dvd (by decide : 32∣1099511627776)
          (show Y ≡ 1099511627768 [MOD 1099511627776] from hh)
        clear * -ys yy finite
        omega
      have bd : 38*(Y/4)<B := by
        linarith only [coord,ys,physical,parent,Nat.zero_le k,Nat.div_mul_le_self Y 4]
      have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
      have paidY:=TriplingInitialInterval38.initial_interval hp hw below
        (Nat.div_pos (Nat.le_of_dvd yp four) (by decide : 0<4)) (bd.trans_le rank)
      have yr : Y=2^2*(Y/4) := (Nat.mul_div_cancel' four).symm
      have slow := ((congrArg P yr).to_iff.trans (label hp (shortcutFork_halvings 2 (Y/4)))).trans paidY
      have g:=below Y yp (by clear * -yt;omega) ((affordable hw four yt deep un).trans_lt
        ((show Y<B by linarith only [coord,ys,physical,parent,Nat.zero_le k]).trans_le rank))
      exact (label hp (adaptive_odd_shift 2 Y yp)).trans (g.symm.trans slow)

#print axioms reduced
end CollatzConjecture.TriplingLowerFirstTwoHeightOne
