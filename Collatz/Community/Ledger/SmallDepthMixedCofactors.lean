import Collatz.Community.Ledger.AdjacentReverseWords
import Collatz.Community.Ledger.MersenneAdjacentPrice

namespace CollatzConjecture.SmallDepthMixedCofactors
open Function
open MersenneFiveWords (Form val normal)
open EvenCoverActualParent (W)
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def B (i : Fin 2) : Form := if i=0 then (245341696180337036492788,1089261790808475313373184) else (1213574399121203981713396,9803356117276277820358656)
def H (i : Fin 2) : Form := if i=0 then (851880889515059154488,3782158995862761504768) else (4213799996948624936504,34039430962764853542912)
def X (i : Fin 2) : Form := if i=0 then (7666928005635532390399,34039430962764853542912) else (37924199972537624428543,306354878664883681886208)
def Y (i : Fin 2) : Form := if i=0 then (30667712022542129561599,136157723851059414171648) else (151696799890150497714175,1225419514659534727544832)
def Rest (i : Fin 2) : Form := if i=0 then (14623504649420799,64925062108545024) else (72334670968127487,584325558976905216)
def V (i : Fin 2) : Form := if i=0 then (76582806550423754113273,340010386766614455386112) else (378814261454081047789817,3060093480899530098475008)
def G (i : Fin 2) : Form := if i=0 then (153165613100847508226548,680020773533228910772224) else (673447575918366307181899,5440166188265831286177792)
def GU (i : Fin 2) : Form := if i=0 then (1378490517907627574038931,6120186961799060196950016) else (6061028183265296764637090,48961495694392481575600128)
def C (i : Fin 2) : Form := if i=0 then (17664602124984266627480746,78426848938210222562869248) else (87377356736726686683364522,705841640443892003065823232)
def CU (i : Fin 2) : Form := if i=0 then (158981419124858399647326713,705841640443892003065823232) else (786396210630540180150280697,6352574763995028027592409088)
def F (i : Fin 2) : Form := if i=0 then (27260188464481892943643,121029087867608368152576) else (134841599902355997968155,1089261790808475313373184)
def FU (i : Fin 2) : Form := if i=0 then (245341696180337036492786,1089261790808475313373184) else (1213574399121203981713394,9803356117276277820358656)
def K (i : Fin 2) : Form := if i=0 then (164,729) else (812,6561)

private def loClock (i : Fin 2) : ℕ := if i=0 then 18 else 21
private def hiClock (i : Fin 2) : ℕ := if i=0 then 15 else 18

theorem parent_shape (i : Fin 2) (z : ℕ) :
    val z (B i) = 244+288*val z (H i) ∧
    2^3 ∣ 56+72*val z (H i) ∧ ¬2^4 ∣ 56+72*val z (H i) := by
  delta MersenneFiveWords.val
  fin_cases i <;> norm_num [B,H] <;> omega

private theorem base_eq (i : Fin 2) (z : ℕ) :
    val z (B i)+12=MersenneFiveWords.base (val z (K i)) := by
  delta MersenneFiveWords.val MersenneFiveWords.base
  fin_cases i <;> norm_num [B,K] <;> omega

private theorem base_ends (i : Fin 2) (z : ℕ) :
    MersenneFiveWords.base (val z (K i))/32-1=val z (X i) ∧
    MersenneFiveWords.base (val z (K i))/2^24-1=val z (Rest i) := by
  delta MersenneFiveWords.val MersenneFiveWords.base
  fin_cases i <;> norm_num [X,Rest,K] <;> omega

theorem depth (i : Fin 2) (z : ℕ) :
    2048*(val z (B i)+12)=6561*val z (V i)+70247 ∧
    1<val z (V i) ∧ ¬3 ∣ val z (V i) := by
  delta MersenneFiveWords.val
  fin_cases i <;> norm_num [B,V] <;> omega

private theorem heads_eq (i : Fin 2) (z : ℕ) :
    65536*(val z (X i)+1)=6561*val z (V i)+70247 ∧
    4*(val z (X i)+1)-1=val z (Y i) := by
  delta MersenneFiveWords.val
  fin_cases i <;> norm_num [X,Y,V] <;> omega

private theorem labels {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

private theorem prices (i : Fin 2) (z : ℕ) :
    normal (val z (B i)) ∧ normal (val z (G i)) ∧ normal (val z (F i)) ∧
    0<val z (G i) ∧ val z (G i)%9=1 ∧ val z (G i)<val z (B i) ∧
    0<val z (F i) ∧ val z (F i)%9=1 ∧ val z (F i)<val z (B i) := by
  delta MersenneFiveWords.normal MersenneFiveWords.val
  fin_cases i <;> norm_num [B,G,F] <;> omega

private theorem upper_forms (i : Fin 2) (z : ℕ) :
    val z (GU i)=9*val z (G i)-1 ∧ val z (FU i)=9*val z (F i)-1 ∧
    val z (CU i)=9*val z (C i)-1 := by
  delta MersenneFiveWords.val
  fin_cases i <;> norm_num [G,GU,F,FU,C,CU] <;> omega

theorem purchased_gap {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (i : Fin 2) (z : ℕ) (below : TriplingAgreementBelowWith W P (val z (B i))) :
    P (val z (X i)) ↔ P (val z (Y i)) := by
  obtain ⟨bp,gp,_,gpos,grow,gsmall,_,_,_⟩ := prices i z
  have cheap : W (val z (G i))<W (val z (B i)) := by
    rw [MersenneAdjacentPrice.exact_fee gp,MersenneAdjacentPrice.exact_fee bp]
    omega
  have bought := below _ gpos grow cheap
  have a := follow inv z (GU i) (X i) (loClock i) 1
    ((by decide +kernel : ∀ j, ok (GU j) (X j) (loClock j) 1=true) i)
  have b := follow inv z (G i) (Y i) (hiClock i) 0
    ((by decide +kernel : ∀ j, ok (G j) (Y j) (hiClock j) 0=true) i)
  rw [(upper_forms i z).1] at a
  exact a.symm.trans (bought.symm.trans b)

theorem ordinary_gap {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (i : Fin 2) (z : ℕ) (below : TriplingAgreementBelowWith W P (val z (B i))) :
    P (81*val z (V i)-1) ↔ P (val z (V i)-1) := by
  have eq := heads_eq i z
  have steps := AdjacentReverseWords.heads eq.1
  rw [Nat.add_sub_cancel] at steps
  have lo := labels inv 16 (81*val z (V i)-1)
  have hi := labels inv 14 (val z (V i)-1)
  rw [steps.1] at lo
  rw [steps.2,eq.2] at hi
  exact lo.trans ((purchased_gap inv i z below).trans hi.symm)

theorem named_paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (i : Fin 2) (z : ℕ) (below : TriplingAgreementBelowWith W P (val z (B i))) :
    P (val z (C i)) ↔ P (9*val z (C i)-1) := by
  obtain ⟨bp,_,fp,_,_,_,fpos,frow,fsmall⟩ := prices i z
  have cheap : W (val z (F i))<W (val z (B i)) := by
    rw [MersenneAdjacentPrice.exact_fee fp,MersenneAdjacentPrice.exact_fee bp]
    omega
  have bought := below _ fpos frow cheap
  have first := follow inv z (C i) (FU i) 8 5
    ((by decide +kernel : ∀ j, ok (C j) (FU j) 8 5=true) i)
  have second := follow inv z (F i) (Y i) 3 0
    ((by decide +kernel : ∀ j, ok (F j) (Y j) 3 0=true) i)
  have last := follow inv z (CU i) (Rest i) 62 35
    ((by decide +kernel : ∀ j, ok (CU j) (Rest j) 62 35=true) i)
  have chain := MersenneFiveWords.chain inv (val z (K i)) (by
    intro f hf
    obtain ⟨nrm,pos,res,sm⟩ := MersenneFiveWords.tariff (val z (K i)) f hf
    have raw : val (val z (K i)) f<val z (B i) := by
      rw [←base_eq i z] at sm;omega
    apply below _ pos res
    rw [MersenneAdjacentPrice.exact_fee nrm,MersenneAdjacentPrice.exact_fee bp]
    omega)
  have ends := base_ends i z
  rw [ends.1,ends.2] at chain
  have eq := upper_forms i z
  rw [eq.2.1] at first
  rw [eq.2.2] at last
  exact first.trans (bought.symm.trans (second.trans
    ((purchased_gap inv i z below).symm.trans (chain.trans last.symm))))

#print axioms parent_shape
#print axioms depth
#print axioms purchased_gap
#print axioms ordinary_gap
#print axioms named_paid
end CollatzConjecture.SmallDepthMixedCofactors
