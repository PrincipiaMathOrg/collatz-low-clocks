import Collatz.Community.Ledger.RunCylinderCoverage
import Collatz.Community.Ledger.CycleFive82CutBase
import Collatz.Community.Ledger.Paper206TwoRiseDischarge

/-!
# The universal three-rise row (3,76,87), with no table/Growth/F71 premise

Existing RunCylinderCoverage supplies exact sparse-candidate coverage;
ThreeRiseSoundness supplies the canonical actual-run semantics. Their
original authors retain credit. This file proves the finite classification,
its whole-row actual-cycle application and the 118-entry residual-table
adapter. It formalizes an existing claimed table row, not a new literature
record or an unconditional 179-minimum theorem. Private numeric chunks are
bounded-memory parts of ONE certificate, not separate research results.
The exact positive integer witness at the end refutes lowering 87 to 86.
-/


/-!
Exact certificate infrastructure for the existing universal row (3,76,87).
The candidate coverage, run semantics and peel lemma are imported from
their original authors. The coefficient table is checked algebraically;
neither its entries nor a Python replay are trusted as a theorem.
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.ThreeRise76
open ThreeRiseArithmetic RunCylinder

abbrev R := ZMod (2^76)

def coefficientData : Array ℕ := #[
  1,
  50371909150609548946091,
  41976590958841290788409,
  13992196986280430262803,
  29850020237398251227313,
  9950006745799417075771,
  53688578065876021304681,
  43082147263930114907939,
  39546670329948146109025,
  63554132593925597649099,
  21184710864641865883033,
  57433479438823504240435,
  69516402296884050359569,
  73544043249570899065947,
  24514681083190299688649,
  33357514936368207702595,
  61491080796065618180289,
  20497026932021872726763,
  32018296885978732048633,
  61044674779269126295635,
  20348224926423042098545,
  57154650792750562978939,
  69423459414859736605737,
  23141153138286578868579,
  7713717712762192956193,
  52943148388196946598155,
  17647716129398982199385,
  31068526618437768539507,
  35542130114784030652881,
  11847376704928010217627,
  3949125568309336739209,
  51688284340045994525827,
  67601337263958213788033,
  47719733663290845735723,
  15906577887763615245241,
  55674101779864087361171,
  43743988501926136926769,
  64953238651251594588347,
  46837034125721972669161,
  65984253859183539835811,
  47180705861699287751649,
  15726901953899762583883,
  55614209801909469807385,
  68909979084579372215219,
  48155947603497898544785,
  66423891685108848461019,
  22141297228369616153673,
  7380432409456538717891,
  27646098711790287379009,
  59587275387872978072427,
  19862425129290992690809,
  56992717527039879843027,
  18997572509013293281009,
  56704433320280646706427,
  44087432348731656708521,
  39881765358215326709219,
  38479876361376550042785,
  12826625453792183347595,
  29461496393235502255577,
  35006453373049941891571,
  62040726941626196243281,
  71052151464484947693851,
  48870005063466423704329,
  66661910838431690180867,
  47406591521448671200001,
  40988151749120998206379,
  64034626400316548348217,
  21344875466772182782739,
  32300913064228835400625,
  61138880172019160746299,
  20379626724006386915433,
  6793208908002128971811,
  27450357544638817463649,
  9150119181546272487883,
  53421948877791639775385,
  42993270867901987731507,
  14331090289300662577169]

def coeff (j : ℕ) : R := (coefficientData[j]!:ℕ)

theorem coeff_zero : coeff 0=1 := by decide

theorem coefficient_recurrence_checked :
    (List.range 76).all (fun j=>decide (coeff (j+1)*3=coeff j))=true := by
  decide +kernel

theorem coeff_eq (j : ℕ) (hj : j≤76) : coeff j=(invThree 76)^j := by
  induction j with
  | zero => simpa using coeff_zero
  | succ j ih =>
    have hj' : j<76 := by omega
    have hrec := (List.all_eq_true.mp coefficient_recurrence_checked) j
      (List.mem_range.mpr hj')
    have hrec' := of_decide_eq_true hrec
    have hinv : (3:R)*invThree 76=1 := by
      simpa only [mul_comm] using invThree_mul 76
    calc
      coeff (j+1)=coeff (j+1)*(3*invThree 76) := by rw [hinv,mul_one]
      _=(coeff (j+1)*3)*invThree 76 := by ring
      _=coeff j*invThree 76 := by rw [hrec']
      _=(invThree 76)^j*invThree 76 := by rw [ih (by omega)]
      _=(invThree 76)^(j+1) := (pow_succ _ _).symm

def term (a p : ℕ) : R := coeff a*((2^p:ℕ):R)

def fastDecode : List ℕ → ℕ
  | [] => 0
  | [p] => (term p p).val
  | [p,q] => (term p p-term p q).val
  | [p,q,r] => (term p p-term p q+term (p+(r-q)) r).val
  | [p,q,r,s] =>
      (term p p-term p q+term (p+(r-q)) r-term (p+(r-q)) s).val
  | _ => 0

theorem fastDecode_eq (ps : List ℕ)
    (hpair : ps.Pairwise (· < ·)) (hb : ∀ p∈ps,p<76)
    (hl : ps.length≤4) : fastDecode ps=decode 76 ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have hp : p≤76 := by have:=hb p (by simp);omega
    cases ps with
    | nil => simp [fastDecode,decode,evalBits,term,coeff_eq p hp]
    | cons q ps =>
      have hpq : p<q := (List.pairwise_cons.mp hpair).1 q (by simp)
      cases ps with
      | nil => simp [fastDecode,decode,evalBits,term,coeff_eq p hp,sub_eq_add_neg]
      | cons r ps =>
        have hqr : q<r := by
          have ht := (List.pairwise_cons.mp hpair).2
          exact (List.pairwise_cons.mp ht).1 r (by simp)
        have hr : r<76 := hb r (by simp)
        have hA : p+(r-q)≤76 := by omega
        cases ps with
        | nil =>
          simp [fastDecode,decode,evalBits,term,coeff_eq p hp,coeff_eq _ hA,sub_eq_add_neg,add_assoc]
        | cons s ps =>
          cases ps with
          | nil =>
            simp [fastDecode,decode,evalBits,term,coeff_eq p hp,coeff_eq _ hA,sub_eq_add_neg,add_assoc]
          | cons t ps => simp at hl;omega

def jump (z : ℕ) : ℕ × ℕ :=
  let v:=peel 512 z
  let y:=(peel 512 (3^v.1*v.2-1)).2
  (v.1,y+1)

def score (z : ℕ) : ℕ :=
  let first:=jump z
  let second:=jump first.2
  first.1+second.1+(peel 512 second.2).1

def good (z : ℕ) : Bool := if z=0 then true else decide (score z≤87)

theorem jump_of_run {a e x y : ℕ} (r : Run a e x y)
    (ha : a≤512) (he : e≤512) : jump (x+1)=(a,y+1) := by
  obtain ⟨t,ht,hto,hxt,hyt⟩:=run_quotient r
  have hodd : y%2=1 := by obtain ⟨k,hk⟩:=r.yodd;omega
  have htop : 3^a*t-1=2^e*y := by omega
  unfold jump
  rw [hxt,peel_eq ha hto]
  dsimp only
  rw [htop,peel_eq he hodd]

theorem score_of_runs {a b c e f g x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (hx : x+1≤2^76) : score (x+1)=a+b+c := by
  have ha:=run_source_bound r1 hx
  have he:=run_fall_bound r1 hx (Q:=160) (by norm_num)
  have hy : y+1≤2^160 := (run_output_bound r1 hx).trans (by norm_num)
  have hb:=run_source_bound r2 hy
  have hf:=run_fall_bound r2 hy (Q:=320) (by norm_num)
  have hz : z+1≤2^320 := (run_output_bound r2 hy).trans (by norm_num)
  have hc:=run_source_bound r3 hz
  obtain ⟨t,ht,hto,hzt,hut⟩:=run_quotient r3
  have h1:=jump_of_run r1 (by omega) (by omega)
  have h2:=jump_of_run r2 (by omega) (by omega)
  simp only [score,h1,h2]
  rw [hzt,peel_eq (by omega : c≤512) hto]

/-- Checks all increasing tails, including every shorter word. -/
def checkTree (leaf : List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, stem => leaf stem
  | fuel+1, lo, stem => leaf stem &&
      (List.range' (lo+1) (75-lo)).all
        (fun p=>checkTree leaf fuel p (stem++[p]))

theorem checkTree_sound (leaf : List ℕ → Bool) (fuel lo : ℕ) (stem : List ℕ)
    (hc : checkTree leaf fuel lo stem=true) (tail : List ℕ)
    (hlen : tail.length≤fuel) (hpair : tail.Pairwise (· < ·))
    (hlo : ∀ p∈tail,lo<p) (hhi : ∀ p∈tail,p<76) :
    leaf (stem++tail)=true := by
  induction fuel generalizing lo stem tail with
  | zero =>
    cases tail with
    | nil => simpa only [checkTree,List.append_nil] using hc
    | cons p tail => simp at hlen
  | succ fuel ih =>
    have hb : leaf stem=true ∧
        (List.range' (lo+1) (75-lo)).all
          (fun p=>checkTree leaf fuel p (stem++[p]))=true := by
      simpa only [checkTree,Bool.and_eq_true] using hc
    cases tail with
    | nil => simpa only [List.append_nil] using hb.1
    | cons p tail =>
      have hpLo:=hlo p (by simp)
      have hpHi:=hhi p (by simp)
      have hpMem : p∈List.range' (lo+1) (75-lo) := by
        simp only [List.mem_range'_1]
        omega
      have hchild:checkTree leaf fuel p (stem++[p])=true :=
        (List.all_eq_true.mp hb.2) p hpMem
      have ht:leaf ((stem++[p])++tail)=true :=
        ih p (stem++[p]) hchild tail (by simpa using hlen)
          (List.pairwise_cons.mp hpair).2
          (List.pairwise_cons.mp hpair).1
          (fun q hq=>hhi q (by simp [hq]))
      simpa only [List.append_assoc,List.singleton_append] using ht

theorem candidate_properties {ps : List ℕ} (h : ps∈candidateWords 76 2) :
    ps.length≤4 ∧ ps.Pairwise (· < ·) ∧ ∀ p∈ps,0<p ∧ p<76 := by
  obtain ⟨j,hj,hps⟩:=List.mem_flatMap.mp h
  obtain ⟨hs,hlen⟩:=List.mem_sublistsLen.mp hps
  have hj' : j<5 := by simpa using hj
  refine ⟨by omega,(List.pairwise_lt_range' 1).sublist hs,?_⟩
  intro p hp
  have hh:=hs.subset hp
  simp only [List.mem_range'_1] at hh
  omega

#print axioms coeff_eq
#print axioms fastDecode_eq
#print axioms score_of_runs
#print axioms checkTree_sound
#print axioms candidate_properties
end CollatzConjecture.ThreeRise76


set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.ThreeRise76
open ThreeRiseArithmetic RunCylinder

def numerator (p q r s : ℕ) : ℕ :=
  3^(p+(r-q))*fastDecode [p,q,r,s]+3^(r-q)*(2^q-2^p)+2^s-2^r

def numeratorCheck (p q r s : ℕ) : Bool :=
  decide (numerator p q r s % 2^(s+88-(p+(r-q)))≠0)

def arithmeticLeaf : List ℕ → Bool
  | [p,q,r,s] => numeratorCheck p q r s
  | ps => good (fastDecode ps)

/-- Exact two-run identity. The sparse positions keep the original
actual rises/descents, so no guessed-prefix soundness premise is needed. -/
theorem two_run_numerator {a b e f x y z : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) :
    3^(a+b)*(x+1)+3^b*(2^(a+e)-2^a)+2^(a+e+b+f)-2^(a+e+b)=
      2^(a+e+b+f)*(z+1) := by
  obtain ⟨t,_,_,hxt,hyt⟩:=run_quotient r1
  obtain ⟨v,_,_,hyv,hzv⟩:=run_quotient r2
  have h1 : 3^a*(x+1)=2^(a+e)*y+2^a := by
    calc
      _=2^a*(3^a*t) := by rw [hxt];ring
      _=2^a*(2^e*y+1) := by rw [hyt]
      _=_ := by rw [pow_add];ring
  have h2 : 3^b*(y+1)=2^(b+f)*z+2^b := by
    calc
      _=2^b*(3^b*v) := by rw [hyv];ring
      _=2^b*(2^f*z+1) := by rw [hzv]
      _=_ := by rw [pow_add];ring
  have hm : 3^(a+b)*(x+1)+3^b*2^(a+e)=
      2^(a+e+b+f)*z+2^(a+e+b)+3^b*2^a := by
    calc
      _=3^b*(3^a*(x+1))+3^b*2^(a+e) := by rw [pow_add];ring
      _=3^b*(2^(a+e)*y+2^a)+3^b*2^(a+e) := by rw [h1]
      _=2^(a+e)*(3^b*(y+1))+3^b*2^a := by ring
      _=2^(a+e)*(2^(b+f)*z+2^b)+3^b*2^a := by rw [h2]
      _=_ := by simp only [pow_add];ring
  have hpow : (2:ℕ)^a≤2^(a+e) := by gcongr;omega
  have hcorr : 3^b*(2^(a+e)-2^a)+3^b*2^a=3^b*2^(a+e) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hpow]
  have hout : 2^(a+e+b+f)*(z+1)=2^(a+e+b+f)*z+2^(a+e+b+f) := by ring
  rw [hout]
  omega

theorem numerator_bound {a b c e f g x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (hsource : x+1=fastDecode [a,a+e,a+e+b,a+e+b+f])
    (hc : numeratorCheck a (a+e) (a+e+b) (a+e+b+f)=true) : a+b+c≤87 := by
  have hn : numerator a (a+e) (a+e+b) (a+e+b+f)=2^(a+e+b+f)*(z+1) := by
    simpa only [numerator,Nat.add_sub_cancel_left,←hsource] using two_run_numerator r1 r2
  have hmod : numerator a (a+e) (a+e+b) (a+e+b+f) %
      2^(a+e+b+f+88-(a+b))≠0 := by
    simpa only [numeratorCheck,Nat.add_sub_cancel_left,decide_eq_true_eq] using hc
  by_contra! hbad
  have hle : a+e+b+f+88-(a+b)≤a+e+b+f+c := by omega
  obtain ⟨t,_,_,hzt,_⟩:=run_quotient r3
  have hdvd : 2^(a+e+b+f+88-(a+b))∣numerator a (a+e) (a+e+b) (a+e+b+f) := by
    rw [hn,hzt,←Nat.mul_assoc,←pow_add]
    refine ⟨2^((a+e+b+f+c)-(a+e+b+f+88-(a+b)))*t,?_⟩
    have heq : (a+e+b+f+88-(a+b))+((a+e+b+f+c)-(a+e+b+f+88-(a+b)))=
        a+e+b+f+c := by omega
    rw [←Nat.mul_assoc,←pow_add,heq]
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

#print axioms two_run_numerator
#print axioms numerator_bound
end CollatzConjecture.ThreeRise76


set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.ThreeRise76
open ThreeRiseArithmetic RunCylinder

def cutPositions (a e b f : ℕ) : List ℕ :=
  [a,a+e,a+e+b,a+e+b+f].takeWhile (fun p=>decide (p<76))

/-- Retains the actual positions that the existing cylinder coverage proof
constructs, instead of forgetting their connection to the two run lengths. -/
theorem actual_positions_source {a b c e f g x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (htotal : 76≤a+b+c) (hx : x+1<2^76) :
    cutPositions a e b f∈candidateWords 76 2 ∧
      x+1=decode 76 (cutPositions a e b f) := by
  let w : List Block := [(a,e),(b,f)]
  have hpref : Chain w (x+1) (z+1) := by
    simpa only [w,List.singleton_append] using (of_actual_run r1).append (of_actual_run r2)
  obtain ⟨t,hzt,_⟩:=r3.quotient
  have hN : 76≤rises w+c := by simpa [rises,w] using htotal
  have hc:=cylinder_root (N:=76) hpref (show 2^c∣z+1 from ⟨t,hzt⟩) hN
  have he:=eval_positions (invThree 76) w 0 0
  simp only [pow_zero,one_mul] at he
  let ps:=(positions 0 w).takeWhile (fun p=>decide (p<76))
  have hp:=positions_pairwise hpref.positive 0
  have hcut:=evalBits_takeWhile (invThree 76) (positions 0 w) hp 0 0 true
  have hcast : ((x+1:ℕ):ZMod (2^76))=evalBits (invThree 76) 0 0 true ps :=
    hc.trans (he.symm.trans hcut)
  have heq : x+1=decode 76 ps := by
    have hv:=congrArg ZMod.val hcast
    simpa only [decode,ZMod.val_natCast,Nat.mod_eq_of_lt hx] using hv
  have hpp : ps.Pairwise (· < ·) := hp.sublist (List.takeWhile_sublist _)
  have hb : ∀ p∈ps,0<p ∧ p<76 := by
    intro p hps
    have hsmall : decide (p<76)=true :=
      List.mem_takeWhile_imp (p:=fun q:ℕ=>decide (q<76)) hps
    exact ⟨positions_above hpref.positive 0 p (List.takeWhile_subset _ hps),
      of_decide_eq_true hsmall⟩
  have hl : ps.length≤4 := by
    have hh:ps.length≤2*w.length :=
      (List.takeWhile_sublist _).length_le.trans_eq (positions_length 0 w)
    simpa only [w,List.length_cons,List.length_nil] using hh
  have hmem : ps∈candidateWords 76 2 := sparse_word_mem hpp hb hl
  simpa [ps,w,positions,cutPositions] using And.intro hmem heq

theorem arithmeticLeaf_short (ps : List ℕ) (hl : ps.length≤3) :
    arithmeticLeaf ps=good (fastDecode ps) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => rfl
    | cons q ps =>
      cases ps with
      | nil => rfl
      | cons r ps =>
        cases ps with
        | nil => rfl
        | cons s ps => simp at hl;omega

/-- Whole-row semantic soundness. The finite computation is filled by
finite_certificate, checked separately in bounded-memory kernel slices. -/
theorem sound_of_certificate (hc : checkTree arithmeticLeaf 4 0 []=true)
    {a b c e f g x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (hx : x+1≤2^76) : a+b+c≤87 := by
  by_cases hsmall : a+b+c<76
  · omega
  by_cases hedge : x+1=2^76
  · have hs : score (x+1)≤87 := by rw [hedge];decide +kernel
    rw [score_of_runs r1 r2 r3 hx] at hs
    exact hs
  have hx' : x+1<2^76 := by omega
  obtain ⟨hmem,hsource⟩:=actual_positions_source r1 r2 r3 (by omega) hx'
  let ps:=cutPositions a e b f
  have hmem' : ps∈candidateWords 76 2 := hmem
  obtain ⟨hlen,hpair,hbounds⟩:=candidate_properties hmem'
  have hleaf : arithmeticLeaf ps=true := by
    simpa only [List.nil_append] using checkTree_sound arithmeticLeaf 4 0 [] hc ps hlen hpair
      (fun p hp=>(hbounds p hp).1) (fun p hp=>(hbounds p hp).2)
  have hfast : x+1=fastDecode ps :=
    hsource.trans (fastDecode_eq ps hpair (fun p hp=>(hbounds p hp).2) hlen).symm
  have ha:=r1.apos
  have he:=r1.epos
  have hb:=r2.apos
  have hf:=r2.epos
  by_cases hspan : a+e+b+f<76
  · have hps : ps=[a,a+e,a+e+b,a+e+b+f] := by
      have haN : a<76 := by omega
      have hqN : a+e<76 := by omega
      have hrN : a+e+b<76 := by omega
      simp [ps,cutPositions,haN,hqN,hrN,hspan]
    rw [hps] at hleaf hfast
    exact numerator_bound r1 r2 r3 hfast hleaf
  · have hshort : ps.length≤3 := by
      by_cases haN : a<76 <;> by_cases hqN : a+e<76 <;> by_cases hrN : a+e+b<76 <;>
        simp [ps,cutPositions,haN,hqN,hrN,hspan]
    have hgood : good (fastDecode ps)=true := by
      simpa only [arithmeticLeaf_short ps hshort] using hleaf
    have hpos : fastDecode ps≠0 := by omega
    have hs : score (fastDecode ps)≤87 := by
      simpa only [good,ite_eq_right hpos,decide_eq_true_eq] using hgood
    rw [←hfast,score_of_runs r1 r2 r3 hx] at hs
    exact hs

#print axioms actual_positions_source
#print axioms sound_of_certificate
end CollatzConjecture.ThreeRise76


set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.ThreeRise76
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic ActualTrueTrough

/-- Actual cycle application of the universal finite-path row. The final
public theorem supplies the closed, kernel-checked certificate. -/
theorem of_height_of_certificate (hc : checkTree arithmeticLeaf 4 0 []=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤76) :
    (∑ i∈range 3,rise w s (j+i))≤87 := by
  have hx : endpoint w (phase w s j)+1≤2^76 := by
    have hp : 0<((endpoint w (phase w s j):ℝ)+1) := by positivity
    have hlog : Real.logb 2 ((endpoint w (phase w s j):ℝ)+1)≤
        Real.logb 2 ((2:ℝ)^76) := by
      change Real.logb 2 ((endpoint w (phase w s j):ℝ)+1)≤(76:ℝ) at hh
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
      exact hh
    have he:=(Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity)).mp hlog
    exact_mod_cast he
  have r1:=actual_run w ha hd hi (phase w s j)
  have r2:=actual_run w ha hd hi (phase w s (j+1))
  have r3:=actual_run w ha hd hi (phase w s (j+2))
  rw [←at_succ] at r1 r2
  have hb:=sound_of_certificate hc r1 r2 r3 hx
  simpa only [rise,sum_range_succ,sum_range_zero,Nat.add_zero,zero_add] using hb

/-- The old six discharged rows together with the first three-rise row. -/
def proved : List Paper206Prefix.Row :=
  Paper206DischargedRows.proved++[(3,76,87)]

/-- Only the as-yet unproved table entries, with this seventh row removed. -/
def PendingRows (w : List ℕ) [NeZero (heavy w).card] : Prop :=
  ∀ R∈Paper206Prefix.grid206,R∉proved →
    ∀ (s : Fin (heavy w).card) (j : ℕ),height w s j≤R.2.1 →
      (∑ i∈range R.1,rise w s (j+i))≤R.2.2

theorem remaining_of_pending_of_certificate (hc : checkTree arithmeticLeaf 4 0 []=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (pending : PendingRows w) : Paper206DischargedRows.RemainingRows w := by
  intro R hmem hnot s j hh
  by_cases heq : R=(3,76,87)
  · subst R
    exact of_height_of_certificate hc w ha hd hi s j hh
  · have hn : R∉proved := by
      intro hm
      rcases List.mem_append.mp hm with hold | hnew
      · exact hnot hold
      · exact heq (List.mem_singleton.mp hnew)
    exact pending R hmem hn s j hh

theorem remaining_row_count :
    (Paper206Prefix.grid206.filter (fun R=>decide (R∉proved))).length=118 := by
  decide +kernel

theorem new_row_mem : (3,76,87)∈Paper206Prefix.grid206 := by decide

/-- A genuine positive integral path attaining 87; it refutes the row
with 86 in place of 87. It is not asserted to be a cycle. -/
theorem tight_integer_path :
    Run 3 5 34170885364688267558295 3603960565806965719039 ∧
    Run 56 1 3603960565806965719039 13087615932931718634366889361407 ∧
    Run 28 2 13087615932931718634366889361407 278840468663647500670964849384630093 ∧
    34170885364688267558295+1≤(2:ℕ)^76 ∧ ¬(3+56+28:ℕ)≤86 := by
  refine ⟨?_,?_,?_,by decide,by decide⟩
  · refine ⟨by decide,by decide,⟨1801980282903482859519,by decide⟩,
      4271360670586033444787,by decide,by decide⟩
  · refine ⟨by decide,by decide,⟨6543807966465859317183444680703,by decide⟩,
      50015,by decide,by decide⟩
  · refine ⟨by decide,by decide,⟨139420234331823750335482424692315046,by decide⟩,
      48755168664946103969093,by decide,by decide⟩

#print axioms of_height_of_certificate
#print axioms remaining_of_pending_of_certificate
#print axioms remaining_row_count
#print axioms tight_integer_path
end CollatzConjecture.ThreeRise76

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
/- Private chunks bound kernel evaluator memory. Together they
prove ONE finite certificate, not separate mathematical results. -/
def checkSlices (p lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun q=>checkTree arithmeticLeaf 2 q [p,q])
attribute [local irreducible] checkSlices checkTree
theorem slices_append {p lo a b : ℕ}
    (ha : checkSlices p lo a=true) (hb : checkSlices p (lo+a) b=true) :
    checkSlices p lo (a+b)=true := by
  unfold checkSlices at ha hb ⊢
  rw [←List.range'_append_1 (s:=lo) (m:=a) (n:=b),List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨ha,hb⟩


end CollatzConjecture.ThreeRise76
