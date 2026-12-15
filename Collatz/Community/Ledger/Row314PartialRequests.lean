import Collatz.Community.Ledger.Row314PartialOwners
import Collatz.Community.Ledger.Row314DetachedAudit

namespace CollatzConjecture.Row314PartialRequests
open Row314PartialOwners (Free Fits Test period)
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314RequestTree (Receipt Tree compose incoming separate avoid back)
open Row314DetachedBook (File Slip Page F L standard)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314RequestedPromotion (Demand)
open Row314CarrySix (Book)
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def slip (p : Page) (j : ℕ) (phase : Form) : Slip :=
  if hi : j < p.gates.length then
    let g := p.gates[j]
    ⟨⟨p.caller,g.form,phase⟩,by
      intro _ t one cheap
      change value (Row314RequestTree.plug g.form (phase)) t%576=82 at one
      change CheapSix (value (Row314RequestTree.plug p.caller (phase)) t) at cheap
      change Shield (value (Row314RequestTree.plug g.form (phase)) t)
      rw [compose] at one cheap ⊢
      exact p.buys g (List.getElem_mem _) _ one cheap⟩
  else
    ⟨⟨p.caller,⟨0,0⟩,phase⟩,fun h => (Nat.lt_irrefl _ h).elim⟩


def p0 := slip (standard .b19683_13824 .of19683_13824 (by decide +kernel))
def p1 := slip (standard .b19683_702 .of19683_702 (by decide +kernel))
def p2 := slip (standard .b19683_7263 .of19683_7263 (by decide +kernel))
def p3 := slip (standard .b2187_1431 .of2187_1431 (by decide +kernel))
def p4 := slip (standard .b2187_2160 .of2187_2160 (by decide +kernel))
def p5 := slip (standard .b243_0 .of243_0 (by decide +kernel))
def p6 := slip (standard .b243_11 .of243_11 (by decide +kernel))
def p7 := slip (standard .b243_142 .of243_142 (by decide +kernel))
def p8 := slip (standard .b243_162 .of243_162 (by decide +kernel))
def p9 := slip (standard .b243_189 .of243_189 (by decide +kernel))
def p10 := slip (standard .b243_31 .of243_31 (by decide +kernel))
def p11 := slip (standard .b243_32 .of243_32 (by decide +kernel))
def p12 := slip (standard .b243_81 .of243_81 (by decide +kernel))
def p13 := slip (standard .b6561_2889 .of6561_2889 (by decide +kernel))
def p14 := slip (standard .b729_135 .of729_135 (by decide +kernel))
def p15 := slip (standard .b729_173 .of729_173 (by decide +kernel))
def p16 := slip (standard .b729_216 .of729_216 (by decide +kernel))
def p17 := slip (standard .b729_297 .of729_297 (by decide +kernel))
def p18 := slip (standard .b729_335 .of729_335 (by decide +kernel))
def p19 := slip (standard .b729_34 .of729_34 (by decide +kernel))
def p20 := slip (standard .b729_378 .of729_378 (by decide +kernel))
def p21 := slip (standard .b729_416 .of729_416 (by decide +kernel))
def p22 := slip (standard .b729_459 .of729_459 (by decide +kernel))
def p23 := slip (standard .b729_54 .of729_54 (by decide +kernel))
def p24 := slip (standard .b729_540 .of729_540 (by decide +kernel))
def p25 := slip (standard .b729_578 .of729_578 (by decide +kernel))
def p26 := slip (standard .b729_621 .of729_621 (by decide +kernel))
def p27 := slip (standard .b729_659 .of729_659 (by decide +kernel))

def file : File := (F 128 (F 256 (F 512 (F 1024 (F 2048 (L [p7 1 ⟨8967,6144⟩,p7 20 ⟨8967,6144⟩,p26 20 ⟨54,512⟩,p13 5 ⟨226,512⟩])
(L [p7 14 ⟨8967,6144⟩]))
(F 2048 (L [p4 10 ⟨339,512⟩,p25 2 ⟨4547,8192⟩])
(F 8192 (L [p26 8 ⟨54,512⟩,p24 1 ⟨111,512⟩,p14 7 ⟨396,512⟩,p23 14 ⟨453,512⟩])
(L [p26 17 ⟨54,512⟩]))))
(F 1024 (F 2048 (L [p12 2 ⟨280,512⟩,p26 11 ⟨54,512⟩])
(L [p9 22 ⟨564,512⟩,p7 12 ⟨8967,6144⟩,p14 10 ⟨396,512⟩,p10 3 ⟨78023,262144⟩]))
(F 2048 (F 4096 (L [p23 11 ⟨453,512⟩])
(F 8192 (L [p0 0 ⟨131,512⟩,p1 0 ⟨473,512⟩])
(L [p26 23 ⟨54,512⟩,p21 12 ⟨3637,8192⟩,p11 8 ⟨137356,262144⟩])))
(L [p21 9 ⟨3637,8192⟩]))))
(F 512 (F 1024 (F 2048 (F 4096 (F 8192 (L [p17 1 ⟨282,512⟩,p6 4 ⟨8184,8192⟩,p10 9 ⟨78023,262144⟩])
(L [p5 17 ⟨451,512⟩,p9 25 ⟨564,512⟩,p26 18 ⟨54,512⟩]))
(L [p12 13 ⟨280,512⟩,p7 11 ⟨8967,6144⟩]))
(F 4096 (F 8192 (L [p12 3 ⟨280,512⟩,p7 15 ⟨8967,6144⟩])
(F 16384 (L [p4 22 ⟨339,512⟩,p23 18 ⟨453,512⟩,p10 18 ⟨78023,262144⟩])
(L [p6 23 ⟨8184,8192⟩,p21 6 ⟨3637,8192⟩,p26 19 ⟨54,512⟩])))
(F 8192 (F 16384 (L [p23 5 ⟨453,512⟩,p18 9 ⟨7278,8192⟩,p25 4 ⟨4547,8192⟩])
(L [p22 3 ⟨168,512⟩,p3 4 ⟨510,512⟩,p6 2 ⟨8184,8192⟩]))
(F 32768 (L [p26 7 ⟨54,512⟩,p23 7 ⟨453,512⟩,p21 4 ⟨3637,8192⟩])
(L [p23 1 ⟨453,512⟩,p6 24 ⟨8184,8192⟩,p10 10 ⟨78023,262144⟩])))))
(F 2048 (F 4096 (F 8192 (L [p4 17 ⟨339,512⟩,p8 12 ⟨109,512⟩,p17 6 ⟨282,512⟩,p18 5 ⟨7278,8192⟩])
(L [p4 21 ⟨339,512⟩,p9 19 ⟨564,512⟩]))
(F 8192 (F 16384 (L [p6 18 ⟨8184,8192⟩,p5 3 ⟨451,512⟩,p4 1 ⟨339,512⟩])
(L [p4 11 ⟨339,512⟩,p12 5 ⟨280,512⟩]))
(L [p6 9 ⟨8184,8192⟩])))
(F 4096 (F 16384 (L [p6 22 ⟨8184,8192⟩,p21 7 ⟨3637,8192⟩,p18 3 ⟨7278,8192⟩])
(L [p9 4 ⟨564,512⟩,p4 16 ⟨339,512⟩]))
(L [p20 4 ⟨225,512⟩]))))
(F 1024 (F 2048 (F 4096 (L [p18 8 ⟨7278,8192⟩,p10 12 ⟨78023,262144⟩])
(F 8192 (L [p23 4 ⟨453,512⟩,p25 5 ⟨4547,8192⟩])
(F 16384 (L [p16 11 ⟨339,512⟩])
(L [p8 15 ⟨109,512⟩,p26 2 ⟨54,512⟩,p8 4 ⟨109,512⟩,p17 3 ⟨282,512⟩]))))
(F 4096 (F 16384 (F 32768 (L [p9 0 ⟨564,512⟩,p2 0 ⟨302,512⟩,p26 10 ⟨54,512⟩])
(L [p22 6 ⟨168,512⟩,p11 7 ⟨137356,262144⟩,p27 14 ⟨9098,8192⟩]))
(L [p5 4 ⟨451,512⟩,p9 5 ⟨564,512⟩,p27 6 ⟨9098,8192⟩]))
(F 8192 (L [p16 18 ⟨339,512⟩])
(F 16384 (F 32768 (L [p25 1 ⟨4547,8192⟩,p7 4 ⟨8967,6144⟩])
(L [p12 14 ⟨280,512⟩,p5 12 ⟨451,512⟩,p22 12 ⟨168,512⟩]))
(L [p21 15 ⟨3637,8192⟩,p27 16 ⟨9098,8192⟩,p19 2 ⟨246250,262144⟩,p10 4 ⟨78023,262144⟩])))))
(F 2048 (F 4096 (F 8192 (F 16384 (L [p26 6 ⟨54,512⟩,p9 16 ⟨564,512⟩,p4 23 ⟨339,512⟩,p21 5 ⟨3637,8192⟩])
(L [p23 8 ⟨453,512⟩]))
(F 65536 (L [p5 16 ⟨451,512⟩,p16 19 ⟨339,512⟩])
(L [p5 1 ⟨451,512⟩,p9 1 ⟨564,512⟩,p2 1 ⟨302,512⟩])))
(F 8192 (F 32768 (L [p8 11 ⟨109,512⟩,p10 8 ⟨78023,262144⟩,p26 12 ⟨54,512⟩])
(L [p12 10 ⟨280,512⟩,p16 7 ⟨339,512⟩,p7 6 ⟨8967,6144⟩]))
(L [p16 3 ⟨339,512⟩,p26 16 ⟨54,512⟩])))
(L [p22 5 ⟨168,512⟩])))))
(F 256 (F 512 (L [p26 1 ⟨54,512⟩,p15 2 ⟨6368,8192⟩,p18 6 ⟨7278,8192⟩,p13 6 ⟨226,512⟩])
(F 1024 (L [p10 16 ⟨78023,262144⟩])
(L [p9 24 ⟨564,512⟩,p23 15 ⟨453,512⟩,p7 19 ⟨8967,6144⟩,p6 1 ⟨8184,8192⟩])))
(F 512 (F 1024 (F 2048 (F 8192 (L [p20 1 ⟨225,512⟩,p4 12 ⟨339,512⟩,p12 1 ⟨280,512⟩])
(L [p16 8 ⟨339,512⟩,p6 11 ⟨8184,8192⟩]))
(L [p26 15 ⟨54,512⟩,p10 2 ⟨78023,262144⟩]))
(F 2048 (L [p6 20 ⟨8184,8192⟩,p13 4 ⟨226,512⟩,p18 2 ⟨7278,8192⟩])
(L [p2 2 ⟨302,512⟩,p9 3 ⟨564,512⟩,p14 4 ⟨396,512⟩,p20 5 ⟨225,512⟩])))
(F 1024 (F 2048 (L [p8 20 ⟨109,512⟩,p11 5 ⟨137356,262144⟩,p10 19 ⟨78023,262144⟩])
(L [p4 4 ⟨339,512⟩,p10 17 ⟨78023,262144⟩]))
(L [p26 22 ⟨54,512⟩,p4 14 ⟨339,512⟩,p25 6 ⟨4547,8192⟩])))))

abbrev bank := file.bank
def Family (b : ℕ) : Prop :=
  ∃ x∈bank.items, ∃ t, b=value x.target t ∧ Free x.source t

def Good (x : Receipt) : Prop :=
  0<x.gate.slope ∧ 0<x.target.slope ∧ x.target.constant%576=82 ∧
    x.target.slope%576=0 ∧ Fits x.source ∧ Test x.source
instance (x : Receipt) : Decidable (Good x) := by unfold Good; infer_instance

theorem count : bank.items.length=149 := by decide +kernel
theorem ordered : bank.ordered=true := by decide +kernel
theorem ready : ∀ x∈bank.items, Good x := by decide +kernel

theorem nonempty {x : Receipt} (mem : x∈bank.items) (t : ℕ) :
    Family (value x.target (period*t)) :=
  ⟨x,mem,period*t,rfl,Row314PartialOwners.stride (ready x mem).2.2.2.2.2 t⟩

theorem origin {b : ℕ} (hit : Family b) : b%576=82 ∧ Shield b := by
  obtain ⟨x,mem,t,rfl,_⟩ := hit
  obtain ⟨pos,_,one,step,fit,_⟩ := ready x mem
  have h := mod_val x.target t 576 _ one step
  exact ⟨h,file.issued x mem pos t h (Row314PartialOwners.old (Row314PartialOwners.image fit t))⟩

theorem whole {b : ℕ} (hit : Family b) : bank.Has b := by
  obtain ⟨x,mem,t,rfl,_⟩ := hit
  exact ⟨x,mem,t,rfl⟩

private theorem direct_form {a d : ℕ}
    (clear : bank.run ⟨a,d⟩ (separate ⟨a,d⟩)=true) (t : ℕ) : ¬bank.Has (a+d*t) :=
  fun h => avoid ordered clear h t rfl

theorem unique : ∀ w gs, Book w gs → ∀ g∈gs, bank.run g.form (incoming w g.form)=true := by
  intro w gs reg
  cases reg <;> decide +kernel

theorem direct : ∀ b, Called Need b → ¬bank.Has b := by
  intro b c
  cases c <;> exact direct_form (by decide +kernel) _

theorem interior : ∀ a b, Row314ConditionalInterior.Transition a b → ¬bank.Has b := by
  rintro a b ⟨_,f,rs,reg,r,mem,u,_,eqn⟩ hit
  have ok : ∀ r∈rs, bank.run r.gate.form (separate r.gate.form)=true := by
    cases reg <;> decide +kernel
  exact avoid ordered (ok r mem) hit u eqn

theorem free {b} (hit : Family b) : ¬Demand b := by
  intro ask
  cases ask with
  | direct c => exact direct _ c (whole hit)
  | carry low edge =>
    obtain ⟨x,mem,t,rfl,absent⟩ := hit
    obtain ⟨w,gs,reg,g,gm,u,rfl,eq⟩ := edge
    obtain ⟨pos,_,_,_,fit,_⟩ := ready x mem
    rw [back ordered (unique _ _ reg _ gm) mem pos eq] at low
    exact Row314PartialOwners.no_price fit absent low
  | inner _ _ step => exact interior _ _ step (whole hit)

#print axioms count
#print axioms ordered
#print axioms ready
#print axioms nonempty
#print axioms origin
#print axioms free
end CollatzConjecture.Row314PartialRequests

namespace CollatzConjecture.Row314PartialAudit

open Row314RequestTree (separate avoid)
open Row314PartialRequests (bank ordered Family whole)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge)
open Row314CheckedSegments (Segment ofList append)
open Row314CompFiveData
open Row314CompFiveGraph

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

private def edgeCheck (e : Edge) : Bool :=
  match e.prior with
  | none => bank.run e.gate.form (separate e.gate.form)
  | some _ => true

private def nodeCheck (_i : ℕ) (n : Node) : Bool := n.edges.all edgeCheck

private def chunk : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => nodeCheck start n && chunk (start+1) ns

private def Checks {start count : ℕ} (segment : Segment header start count) : Prop :=
  ∀ k n, segment.get k = some n → nodeCheck (start+k) n = true

private theorem get_checked {start : ℕ} {ns : List Node} (ok : chunk start ns = true)
    {k : ℕ} {n : Node} (hit : ns[k]? = some n) : nodeCheck (start+k) n=true := by
  induction ns generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a=n := Option.some.inj hit
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have next := ih tail (show rest[k]?=some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using next

private theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (audit : chunk start ns=true) : Checks (ofList ok) := by
  intro k n hit
  exact get_checked audit (show ns[k]?=some n from hit)

private theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a)=start+k := by omega
    exact eq ▸ hi _ _ hit

-- BEGIN checked graph segments
private theorem part0_audit : Checks part0 := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks part1 := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks part2 := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks part3 := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks part4 := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks part5 := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks part6 := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks part7 := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks part8 := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks part9 := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks part10 := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks part11 := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks part12 := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks part13 := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks part14 := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks part15 := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks part16 := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks part17 := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks part18 := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks part19 := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks part20 := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks part21 := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks part22 := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks part23 := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks part24 := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks part25 := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled
-- END checked graph segments

/-- All 149 unsplit receipts avoid every selected terminal. -/
theorem excluded {i u c : ℕ} (term : Used i u c) : ¬Family c := by
  induction term with
  | @primitive i u n e hit mem bare =>
    intro member
    have eok := List.all_eq_true.mp (audit _ _ hit) _ mem
    simp only [edgeCheck,bare] at eok
    exact avoid (g:=e.gate.form) ordered eok (whole member) u rfl
  | via _ _ _ _ _ _ _ ih => exact ih

theorem unmarked {c : ℕ} (h : Family c) (v : ℕ) : ¬Row314CostedPointed.terminal v c := by
  rintro ⟨_,_,used,_⟩
  exact excluded used h

open Row314CommonRank (parent Guard Below)
open ThreeLowPairRank (Q)
open Row314RequestedPromotion (weight Callback)
open Row314BatchSeedCriterion (Covered)

theorem outside {h} (cb : Callback h) : ¬Family (parent h) := by
  intro hit
  rcases Row314RequestedPromotion.requested_or_terminal cb with req|⟨a,term⟩
  · exact Row314PartialRequests.free hit req
  exact unmarked hit a term

def Source (h : ℕ) : Prop :=
  Row314DetachedAudit.Source h ∧ ¬Family (parent h)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → Below weight P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine Row314DetachedAudit.open_steps_iff.trans ⟨?_,?_⟩
  · exact fun all h z => all h z.1
  exact fun rest h s => rest h ⟨s,outside s.1.2.1⟩

#print axioms excluded
#print axioms unmarked
#print axioms outside
#print axioms open_steps_iff
end CollatzConjecture.Row314PartialAudit
