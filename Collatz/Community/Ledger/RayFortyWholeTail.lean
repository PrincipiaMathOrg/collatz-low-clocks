import Collatz.Community.Ledger.RayFortyPaidDoors
import Collatz.Community.Ledger.DirectInteriorWalletPrice
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
namespace CollatzConjecture.RayFortyWholeTail
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open RayFortyPaidDoors (b x)
open FifthBatchPhysical (cost stock)
open Row314LocalizedFootprints (LowDonors)
open private endpoints_labels endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
private theorem door {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (f lo hi : Form) (j t : ℕ) (pos : 0 < f.constant) (prec : 2^j∣f.slope)
    (l : endpoint f j=lo) (r : endpoint (upper f) j=hi) (p : Q P (value f t)) :
    P (value lo t) ↔ P (value hi t) := by
  obtain ⟨a,b⟩:=endpoints_labels inv (k:=t) pos prec
  rw [l] at a
  rw [r] at b
  exact a.symm.trans (p.trans b)

private theorem affordable {P : ℕ → Prop} (extra : ℕ → Prop) (t c : ℕ)
    (pos : 0 < c) (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c)
    (floor : Row314StratifiedPrice.Floor LowDonors c) (small : c<2^30*b t)
    (below : Below (cost extra) P (b t)) : Q P c := by
  apply below c pos (by omega)
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [RayFortyPaidDoors.buyer]
  by_cases mark : RayFortyPaidDoors.Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount mark]
    exact small.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained mark,
      DirectInteriorWalletPrice.floor_stock five nr floor]
  exact Nat.mul_lt_mul_of_pos_left small k
private theorem endvalue (f endform : Form) (j u : ℕ) (prec : 2^j∣f.slope)
    (same : endpoint f j=endform) : shortcutStep^[j] (value f u)=value endform u := by
  simpa only [same] using endpoint_value f j u prec

private theorem follow_label {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j a : ℕ) :
    P a ↔ P (shortcutStep^[j] a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

private abbrev node32_0 (t : ℕ) := 77740676366934322+60798594969501696*t
private theorem floor32_0 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_0 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (77740676366934322+60798594969501696*t)%38654705664=110451958066%38654705664
  omega
private theorem link32_0 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (40125677255+31381059609*t) ↔ P (9750539572211+7625597484987*t) := by
  apply door inv ⟨77740676366934322,60798594969501696⟩ ⟨40125677255,31381059609⟩ ⟨9750539572211,7625597484987⟩ 51 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_0 t) (by unfold node32_0;omega) (by unfold node32_0;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_0;omega) (floor32_0 t) (by unfold node32_0 b;omega) below
private abbrev node32_1 (t : ℕ) := 25187979142886713138+19698744770118549504*t
private theorem floor32_1 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_1 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (25187979142886713138+19698744770118549504*t)%12524124635136=35786434406194%12524124635136
  omega
private theorem link32_1 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (9750539572211+7625597484987*t) ↔ P (789793705348996+617673396283947*t) := by
  apply door inv ⟨25187979142886713138,19698744770118549504⟩ ⟨9750539572211,7625597484987⟩ ⟨789793705348996,617673396283947⟩ 53 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_1 t) (by unfold node32_1;omega) (by unfold node32_1;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_1;omega) (floor32_1 t) (by unfold node32_1 b;omega) below
private abbrev node32_2 (t : ℕ) := 442757445871055410+346266997912240128*t
private theorem floor32_2 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_2 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (442757445871055410+346266997912240128*t)%220150628352=629058417202%220150628352
  omega
private theorem link32_2 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (789793705348996+617673396283947*t) ↔ P (3250179857405+2541865828329*t) := by
  apply door inv ⟨442757445871055410,346266997912240128⟩ ⟨789793705348996,617673396283947⟩ ⟨3250179857405,2541865828329⟩ 44 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_2 t) (by unfold node32_2;omega) (by unfold node32_2;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_2;omega) (floor32_2 t) (by unfold node32_2 b;omega) below
private abbrev node32_3 (t : ℕ) := 2865832293714143968306+2241279404955710521344*t
private theorem floor32_3 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node32_3 t) := by
  apply Or.inl;apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220, Row314JointCheap.book729_220[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),(303674517071420+237494511599616*t),?_,?_⟩
  · refine ⟨Row314FootRank.b81_64,.of81_64,Row314FootRank.b81_64[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(303674517071420+237494511599616*t))%663552=1189522%663552
    omega
  · change (2865832293714143968306+2241279404955710521344*t)=12287026+9437184*(303674517071420+237494511599616*t)
    ring
private theorem link32_3 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (120377031761+94143178827*t) ↔ P (7108143348447214+5559060566555523*t) := by
  apply door inv ⟨2865832293714143968306,2241279404955710521344⟩ ⟨120377031761,94143178827⟩ ⟨7108143348447214,5559060566555523⟩ 63 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node32_3 t) (by unfold node32_3;omega) (by unfold node32_3;omega)
    (by unfold Row314OwnThreeFourFive.Raised node32_3;omega) (floor32_3 t) (by unfold node32_3 b;omega) below
theorem pay32 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (2842015265+2^32*u))) : Q P (b (2842015265+2^32*u)) := by
  let t := 2842015265+2^32*u
  obtain ⟨bl,bu,_,_⟩:=RayFortyPaidDoors.arms inv t
  change P (9*b t-1) ↔ P (3*x t-4) at bu
  rw [show 3*x t-4=(120377031761+94143178827*t) by unfold x;omega] at bu
  have left := bl.trans ((link32_0 inv extra t below).trans ((link32_1 inv extra t below).trans ((link32_2 inv extra t below))))
  have right := bu.trans ((link32_3 inv extra t below))
  have e0 : shortcutStep^[32] (3250179857405+2541865828329*t)=(651631024152234016550+984770902183611232881*u) := by
    rw [show (3250179857405+2541865828329*t)=(7224021488943067299590+10917230603493005328384*u) by unfold t;ring]
    exact endvalue ⟨7224021488943067299590,10917230603493005328384⟩ ⟨651631024152234016550,984770902183611232881⟩ 32 u (by decide) (by decide +kernel)
  have e1 : shortcutStep^[32] (7108143348447214+5559060566555523*t)=(651631024152234016550+984770902183611232881*u) := by
    rw [show (7108143348447214+5559060566555523*t)=(15798934996318488184505809+23875983329839202653175808*u) by unfold t;ring]
    exact endvalue ⟨15798934996318488184505809,23875983329839202653175808⟩ ⟨651631024152234016550,984770902183611232881⟩ 32 u (by decide) (by decide +kernel)
  have al:=(follow_label inv 32 (3250179857405+2541865828329*t))
  have ar:=(follow_label inv 32 (7108143348447214+5559060566555523*t))
  rw [e0] at al
  rw [e1] at ar
  exact left.trans (al.trans (ar.symm.trans right.symm))
#print axioms pay32
private abbrev node65_0 (t : ℕ) := 7642219450164538606642+5976745079881894723584*t
private theorem floor65_0 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node65_0 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b13824_11442,.b13824_11442Path,Row314JointInterior.b13824_11442[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (7642219450164538606642+5976745079881894723584*t)%4831838208=13663044658%4831838208
  omega
private theorem link65_0 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (40125677255+31381059609*t) ↔ P (5181836501194417802+4052555153018976267*t) := by
  apply door inv ⟨7642219450164538606642,5976745079881894723584⟩ ⟨40125677255,31381059609⟩ ⟨5181836501194417802,4052555153018976267⟩ 66 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node65_0 t) (by unfold node65_0;omega) (by unfold node65_0;omega)
    (by unfold Row314OwnThreeFourFive.Raised node65_0;omega) (floor65_0 t) (by unfold node65_0 b;omega) below
private abbrev node65_1 (t : ℕ) := 14926209862985355826+11673330234144325632*t
private theorem floor65_1 (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (node65_1 t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (14926209862985355826+11673330234144325632*t)%1207959552=1579979314%1207959552
  omega
private theorem link65_1 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t : ℕ) (below : Below (cost extra) P (b t)) : P (120377031761+94143178827*t) ↔ P (263264568459083+205891132094649*t) := by
  apply door inv ⟨14926209862985355826,11673330234144325632⟩ ⟨120377031761,94143178827⟩ ⟨263264568459083,205891132094649⟩ 57 t (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply affordable extra t (node65_1 t) (by unfold node65_1;omega) (by unfold node65_1;omega)
    (by unfold Row314OwnThreeFourFive.Raised node65_1;omega) (floor65_1 t) (by unfold node65_1 b;omega) below
theorem pay65 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (21867814926590260769+2^65*u))) : Q P (b (21867814926590260769+2^65*u)) := by
  let t := 21867814926590260769+2^65*u
  obtain ⟨bl,bu,_,_⟩:=RayFortyPaidDoors.arms inv t
  change P (9*b t-1) ↔ P (3*x t-4) at bu
  rw [show 3*x t-4=(120377031761+94143178827*t) by unfold x;omega] at bu
  have left := bl.trans ((link65_0 inv extra t below))
  have right := bu.trans ((link65_1 inv extra t below))
  have e0 : shortcutStep^[65] (5181836501194417802+4052555153018976267*t)=(54951523530680148929044771170923+92709463147897837085761925410587*u) := by
    rw [show (5181836501194417802+4052555153018976267*t)=(88620526066018647498960091346146587125+149512895504667811135127314759830994944*u) by unfold t;ring]
    exact endvalue ⟨88620526066018647498960091346146587125,149512895504667811135127314759830994944⟩ ⟨54951523530680148929044771170923,92709463147897837085761925410587⟩ 65 u (by decide) (by decide +kernel)
  have e1 : shortcutStep^[65] (263264568459083+205891132094649*t)=(54951523530680148929044771170923+92709463147897837085761925410587*u) := by
    rw [show (263264568459083+205891132094649*t)=(4502389171671932505154706667984164+7596042041592633802526409325805568*u) by unfold t;ring]
    exact endvalue ⟨4502389171671932505154706667984164,7596042041592633802526409325805568⟩ ⟨54951523530680148929044771170923,92709463147897837085761925410587⟩ 65 u (by decide) (by decide +kernel)
  have al:=(follow_label inv 65 (5181836501194417802+4052555153018976267*t))
  have ar:=(follow_label inv 65 (263264568459083+205891132094649*t))
  rw [e0] at al
  rw [e1] at ar
  exact left.trans (al.trans (ar.symm.trans right.symm))
#print axioms pay65
end CollatzConjecture.RayFortyWholeTail
