import Collatz.Community.Ledger.Row314PromotionFamilies
import Collatz.Community.Ledger.Row314SparseIntersection
import Collatz.Community.Ledger.ForwardSourceReduction

namespace CollatzConjecture.Row314OriginalThreads

open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (parent Below)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314OppositeAnchorSixDonor (miss)
open Row314CarrySix (Edge)
open Row314Ray40Price (buyer)
open Row314SparseIntersection (Member Block)
open Row314TerminalFreeBlocks (FreeBlock)
open OneFamilyChainEndToEnd (label_iterate)
open private legacy from Collatz.Community.Ledger.Row314PromotionFamilies
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 8192

/-- An arbitrary walk through smaller actual height-one requests.
Its witnesses have no repriced costs or promoted callers. -/
inductive Walk (b : ℕ) : ℕ → ℕ → Prop where
  | stay (x : ℕ) : Walk b x x
  | step (x : ℕ) : Walk b x (shortcutStep x)
  | gate {c : ℕ} : c%576=82 → Shield c → c<b → Walk b c (9*c-1)
  | rev {x y} : Walk b x y → Walk b y x
  | join {x y z} : Walk b x y → Walk b y z → Walk b x z

variable {b x y : ℕ} {P : ℕ → Prop}

theorem Walk.labels (w : Walk b x y) (inv : Inv P) (price : old b=L*b)
    (below : Below old P b) : P x ↔ P y := by
  induction w with
  | stay => rfl
  | step => exact inv _
  | @gate c one held less =>
    apply below c (by omega) (by omega)
    rw [price]
    exact (Row314CriticalOriginal.cap_shield one held).trans_lt (Nat.mul_lt_mul_of_pos_left less lp)
  | rev _ ih => exact ih.symm
  | join _ _ i j => exact i.trans j

theorem Walk.clock (b j z : ℕ) : Walk b z (shortcutStep^[j] z) := by
  induction j with
  | zero => exact .stay z
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.join (.step _)

theorem Walk.ray (b a d j l s : ℕ) (dv : 2^j ∣ d)
    (check : shortcutStep^[j] a=l ∧ shortcutSlope j a*(d/2^j)=s) (t : ℕ) :
    Walk b (a+d*t) (l+s*t) := by
  have w := Walk.clock b j (a+d*t)
  rw [ForwardSourceReduction.iterate_on_ray dv,check.1,check.2] at w
  exact w

theorem Walk.high (b a d j l s : ℕ) (pos : 0<a) (dv : 2^j ∣ 9*d)
    (check : shortcutStep^[j] (9*a-1)=l ∧ shortcutSlope j (9*a-1)*(9*d/2^j)=s) (t : ℕ) :
    Walk b (9*(a+d*t)-1) (l+s*t) := by
  rw [show 9*(a+d*t)-1=9*a-1+(9*d)*t by rw [Nat.mul_add,← Nat.mul_assoc]; omega]
  exact Walk.ray b _ _ j _ _ dv check t

theorem Walk.paid (w : Walk b b (9*b-1)) (price : old b=L*b) :
    ¬Active old b := by
  rintro ⟨_,P,inv,below,bad⟩
  exact bad (w.labels inv price below)

theorem active_shield (act : Active old b) (free : ∀ h, ¬Row314CostedPointed.terminal h b) :
    Shield b ∧ old b=L*b := by
  obtain ⟨h,rfl,_,cb,_⟩ := Row314CriticalOriginal.critical act
  have one := (Row314CostedPointed.only_height_one cb).1
  have nd : ¬Discounted (parent h) := by
    rintro ⟨_,k,_,_,_,term,_⟩
    exact free k term
  have held : Shield (parent h) := by
    rcases (cb.resolve_right nd).1.1 with ⟨_,yes⟩|⟨five,_⟩
    · exact yes
    change (82+288*h)%576=82 at one
    omega
  exact ⟨held,Row314CriticalOriginal.at_shield one held nd⟩

abbrev seven (t : ℕ) := 7938876672658+10567230160896*t
abbrev eight (t : ℕ) := 279101133010+371504185344*t
abbrev nine (t : ℕ) := 882097408018+1174136684544*t
abbrev root (t : ℕ) := 45426610+60466176*t

theorem free (t : ℕ) (h : ℕ) : ¬Row314CostedPointed.terminal h (seven t) := by
  refine Row314TerminalFreeBlocks.unmarked ?_ h
  exact ⟨(1223461522,1358954496),by decide +kernel,
    by change (7938876672658+10567230160896*t)%1358954496=1223461522%1358954496; omega⟩

theorem incoming {a t} (hit : Edge a (seven t)) : a=root t := by
  obtain ⟨f,gs,reg,g,mem,u,ha,eqn⟩ := hit
  have ok : ∀ g ∈ gs,
      7938876672658 % Nat.gcd g.form.slope 10567230160896 ≠
        g.form.constant % Nat.gcd g.form.slope 10567230160896 ∨
        (f=⟨45426610,30233088⟩ ∧ g.form=⟨7938876672658,5283615080448⟩) := by
    cases reg <;> decide +kernel
  rcases ok g mem with sep|⟨hf,hg⟩
  · exact (miss (w:=t) (t:=u) sep eqn).elim
  rw [hf] at ha
  rw [hg] at eqn
  change a=45426610+30233088*u at ha
  change 7938876672658+10567230160896*t=7938876672658+5283615080448*u at eqn
  unfold root
  omega

theorem isolated {a t} : ¬Row314ConditionalInterior.Transition a (seven t) := by
  rintro ⟨_,f,rs,reg,r,mem,u,_,eqn⟩
  have ok : ∀ r ∈ rs,
      7938876672658 % Nat.gcd r.gate.form.slope 10567230160896 ≠
        r.gate.form.constant % Nat.gcd r.gate.form.slope 10567230160896 := by
    cases reg <;> decide +kernel
  exact miss (w:=t) (t:=u) (ok r mem) eqn

theorem requested {t} (held : Shield (seven t)) : CheapSix (root t) := by
  have specific (z : ℕ) (h : Shield z) (addr : z=seven t) : CheapSix (root t) := by
    cases h with
    | seed _ why =>
      rcases why with direct|⟨a,low,edge⟩
      · unfold seven at addr
        cases direct <;> omega
      rw [addr] at edge
      exact incoming edge ▸ low
    | next _ step => rw [addr] at step; exact (isolated step).elim
  exact specific _ held rfl

theorem companions {t} (low : CheapSix (root t)) : Shield (eight t) ∧ Shield (nine t) := by
  have cheap : CheapSix (value ⟨45426610,30233088⟩ (2*t)) := by
    change CheapSix (45426610+30233088*(2*t))
    rw [show 45426610+30233088*(2*t)=root t by unfold root; omega]
    exact low
  constructor
  · refine legacy .b6561_3297 .of6561_3297 (by decide +kernel) (by unfold eight; omega)
      (Row314FootRank.b6561_3297[8]'(by decide +kernel)) (List.getElem_mem (by decide +kernel)) ?_ cheap
    change 279101133010+371504185344*t=279101133010+185752092672*(2*t)
    omega
  refine legacy .b6561_3297 .of6561_3297 (by decide +kernel) (by unfold nine; omega)
    (Row314FootRank.b6561_3297[9]'(by decide +kernel)) (List.getElem_mem (by decide +kernel)) ?_ cheap
  change 882097408018+1174136684544*t=882097408018+587068342272*(2*t)
  omega

theorem triangle {t} (held : Shield (seven t)) : Walk (seven t) (seven t) (9*seven t-1) := by
  obtain ⟨e,n⟩ := companions (requested held)
  have we : Walk (seven t) (eight t) (9*eight t-1) :=
    .gate (by unfold eight; omega) e (by unfold eight seven; omega)
  have wn : Walk (seven t) (nine t) (9*nine t-1) :=
    .gate (by unfold nine; omega) n (by unfold nine seven; omega)
  have l := Walk.ray (seven t) 7938876672658 10567230160896 29 2619527627 3486784401
    (by decide +kernel) (by decide +kernel) t
  have r := Walk.high (seven t) 7938876672658 10567230160896 29 7858582880 10460353203
    (by decide) (by decide +kernel) (by decide +kernel) t
  have el := Walk.ray (seven t) 279101133010 371504185344 21 7858582880 10460353203
    (by decide +kernel) (by decide +kernel) t
  have er := Walk.high (seven t) 279101133010 371504185344 21 212181737750 282429536481
    (by decide) (by decide +kernel) (by decide +kernel) t
  have nl := Walk.ray (seven t) 882097408018 1174136684544 29 212181737750 282429536481
    (by decide +kernel) (by decide +kernel) t
  have nr := Walk.high (seven t) 882097408018 1174136684544 29 2619527627 3486784401
    (by decide) (by decide +kernel) (by decide +kernel) t
  exact ((((((l.join nr.rev).join wn.rev).join nl).join er.rev).join we.rev).join el).join r.rev

/-- Every even parameter of this gate, whether the incoming source
was discounted or not. This includes 244+192*t for all t. -/
theorem even_seven (t : ℕ) : ¬Active old (seven t) := by
  intro act
  obtain ⟨held,price⟩ := active_shield act (free t)
  exact (triangle held).paid price act

theorem original_seven (t : ℕ) : ¬Active old (1297140956301970+1014454095446016*t) := by
  rw [show 1297140956301970+1014454095446016*t=seven (122+96*t) by unfold seven; omega]
  exact even_seven _

#print axioms Walk.paid
#print axioms requested
#print axioms triangle
#print axioms even_seven
#print axioms original_seven
end CollatzConjecture.Row314OriginalThreads
