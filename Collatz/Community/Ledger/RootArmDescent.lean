import Collatz.Community.Ledger.RootArmLines
import Collatz.Community.Ledger.RootArmSelector

/-!
# Forward descent on the selected native arms

Every primitive terminal c selected at root46 has an iterate of each
actual owner arm below 7c. If either arm never falls below c, the original
selected index, owner, and terminal are one of 35 explicit affine records.
The list is an upper bound on exceptions, with no claim of nontermination.
-/
namespace CollatzConjecture.RootArmLines
open Function

def T (v : ℕ) := if v%2=0 then v/2 else (3*v+1)/2
def Bound (o c : ℕ) : Prop := (∃ i : ℕ, T^[i] o < c) ∧ (∃ j : ℕ, T^[j] (9*o-1) < c)
def occ (L : List Line) (i o c : ℕ) : Prop :=
  ∃ w ∈ L, w.index=i ∧ ∃ t, o=w.a+w.s*t ∧ c=w.b+w.m*t
end CollatzConjecture.RootArmLines
namespace CollatzConjecture.RootArmLines
open Function

private def nextStride (a s : ℕ) := if a%2=0 then s/2 else 3*(s/2)

private theorem arm_step (a s t : ℕ) (even : s%2=0) :
    T (a+s*t)=T a+nextStride a s*t := by
  have prod : s*t=2*((s/2)*t) := by rw [←Nat.mul_assoc,show 2*(s/2)=s by omega]
  rw [prod]
  have parity : (a+2*((s/2)*t))%2=a%2 := by omega
  unfold T nextStride
  rw [parity]
  split
  · omega
  · rw [Nat.mul_assoc]; omega

/-- Scan clock zero, then advance while the stride is even and fuel remains.
Every step removes precisely one factor of two from a positive stride. -/
private def armSearch (pred : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,a,s => pred a s
  | n+1,a,s => pred a s || (s%2==0 && armSearch pred n (T a) (nextStride a s))

private theorem arm_witness {pred : ℕ → ℕ → Bool} {fuel a s : ℕ}
    (h : armSearch pred fuel a s=true) :
    ∃ j a' s' : ℕ, pred a' s'=true ∧ ∀ t, T^[j] (a+s*t)=a'+s'*t := by
  induction fuel generalizing a s with
  | zero => exact ⟨0,a,s,h,fun _ => rfl⟩
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with here|past
    · exact ⟨0,a,s,here,fun _ => rfl⟩
    obtain ⟨even,next⟩ := Bool.and_eq_true_iff.mp past
    obtain ⟨j,a',s',ok,spec⟩ := ih next
    refine ⟨j+1,a',s',ok,fun t => ?_⟩
    rw [iterate_succ_apply,arm_step _ _ _ (beq_iff_eq.mp even),spec]

/-- Both original arms have a uniformly affordable iterate through the
first 32 clocks supported by the dyadic stride. A zero intercept is
handled at clock zero to respect truncated natural subtraction at zero. -/
def hit (w : Line) (k : ℕ) : Bool :=
  let budget (a s : ℕ) := decide (a<k*w.b ∧ s≤k*w.m)
  if w.a=0 then budget 0 (9*w.s)
  else armSearch budget 32 w.a w.s && armSearch budget 32 (9*w.a-1) (9*w.s)

theorem hit_sound {w : Line} {k : ℕ} (ok : hit w k = true) (t : ℕ) :
    Bound (w.a+w.s*t) (k*(w.b+w.m*t)) := by
  change (if w.a=0 then decide (0<k*w.b ∧ 9*w.s≤k*w.m) else _) = true at ok
  by_cases zero : w.a=0
  · rw [ite_eq_left zero] at ok
    obtain ⟨c,d⟩ := of_decide_eq_true ok
    have scaled := Nat.mul_le_mul_right t d
    rw [zero,zero_add,Nat.mul_add,←Nat.mul_assoc k]
    refine ⟨⟨0,?_⟩,⟨0,?_⟩⟩ <;> simp only [iterate_zero_apply]
    · have lo := Nat.mul_le_mul_right t (show w.s≤k*w.m by omega)
      omega
    · rw [←Nat.mul_assoc]; omega
  · rw [ite_eq_right zero] at ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    have pay {a s : ℕ}
        (yes : armSearch (fun a s => decide (a<k*w.b ∧ s≤k*w.m)) 32 a s=true) :
        ∃ j, T^[j] (a+s*t)<k*(w.b+w.m*t) := by
      obtain ⟨j,a',s',good,spec⟩ := arm_witness yes
      obtain ⟨c,d⟩ := of_decide_eq_true good
      refine ⟨j,?_⟩
      rw [spec,Nat.mul_add,←Nat.mul_assoc k]
      exact Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right _ d)
    refine ⟨pay left,?_⟩
    have base : 9*(w.a+w.s*t)-1=(9*w.a-1)+(9*w.s)*t := by
      rw [Nat.mul_add,←Nat.mul_assoc]; omega
    rw [base]
    exact pay right

theorem plain {o c : ℕ} (row : o%2304=2098) (small : 243*o+10<128*c) : Bound o c := by
  let t := o/2304
  have input : 2098+2304*t=o := by
    have h := Nat.mod_add_div o 2304
    rw [row] at h
    exact h
  have upper : 9*o-1=18881+20736*t := by omega
  have lowerPath : armSearch (fun a s => decide (a=443 ∧ s=486)) 7 2098 2304=true := by
    decide +kernel
  have upperPath : armSearch (fun a s => decide (a=3983 ∧ s=4374)) 7 18881 20736=true := by
    decide +kernel
  obtain ⟨i,_,_,good,lo⟩ := arm_witness lowerPath
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true good
  obtain ⟨j,_,_,good,hi⟩ := arm_witness upperPath
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true good
  refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
  · rw [←input,lo]; omega
  · rw [upper,hi]; omega

#print axioms hit_sound
#print axioms plain
end CollatzConjecture.RootArmLines

namespace CollatzConjecture.RootArmLines
open Row314GraphModularAvoid (Safe In)
/-- The literal exceptional records of n-c4898ba16b in its original order.
Each line stores the node, owner constant and slope, terminal constant and slope. -/
def exceptions : List Line := [
⟨3246,2490418,11943936,3151954,15116544⟩,
⟨4273,1502002,2239488,1582354,2359296⟩,
⟨196,942130,1119744,992530,1179648⟩,
⟨87,15922,124416,28306,221184⟩,
⟨1958,1156402,2239488,256978,497664⟩,
⟨1958,1156402,2239488,456850,884736⟩,
⟨215,98866,1492992,175762,2654208⟩,
⟨2008,347698,746496,618130,1327104⟩,
⟨1988,223282,248832,396946,442368⟩,
⟨1951,57394,248832,102034,442368⟩,
⟨97,181810,248832,323218,442368⟩,
⟨398,11317042,80621568,2514898,17915904⟩,
⟨409,132249394,161243136,29388754,35831808⟩,
⟨3993,21051442,80621568,35524306,136048896⟩,
⟨4019,12701746,26873856,17841682,37748736⟩,
⟨4020,26138674,26873856,36716050,37748736⟩,
⟨2951,11022130,26873856,15482386,37748736⟩,
⟨1872,98244658,241864704,184000978,452984832⟩,
⟨1015,30023218,35831808,31629394,37748736⟩,
⟨1600,28239922,80621568,52890130,150994944⟩,
⟨1638,68550706,80621568,128387602,150994944⟩,
⟨1106,2287666,8957952,2711314,10616832⟩,
⟨1106,5273650,8957952,6250258,10616832⟩,
⟨1106,7264306,8957952,8609554,10616832⟩,
⟨4289,18586162,322486272,22028050,382205952⟩,
⟨3307,102193714,322486272,121118482,382205952⟩,
⟨3340,25788466,161243136,48298834,301989888⟩,
⟨1924,106410034,161243136,199293778,301989888⟩,
⟨886,2895922,13436928,4067794,18874368⟩,
⟨3922,19692082,26873856,27660754,37748736⟩,
⟨3183,7651378,107495424,4030354,56623104⟩,
⟨3183,43483186,107495424,22904722,56623104⟩,
⟨3183,79314994,107495424,41779090,56623104⟩,
⟨3185,34525234,53747712,18186130,28311552⟩,
⟨4864,33529906,35831808,37721170,40310784⟩]

def splitAtIndex (i : ℕ) : ℕ :=
  if i = 1106 then 9 else
  if i = 1958 ∨ i = 3183 then 3 else
  if i = 2008 ∨ i = 2018 then 2 else 1

def slice (w : Line) (r k : ℕ) : Line :=
  ⟨w.index, w.a + w.s*r, w.s*k, w.b + w.m*r, w.m*k⟩

def verified (test : Line → ℕ → Bool) (w : Line) : Bool :=
  let k := splitAtIndex w.index
  (List.range k).all fun r =>
    decide ((r,k) ∈ barred w.index) ||
      let z := slice w r k
      test z 7 && (test z 1 || decide (z ∈ exceptions))

theorem use_checks {test : Line → ℕ → Bool}
    (valid : ∀ {w : Line} {k : ℕ}, test w k = true → ∀ t : ℕ,
      Bound (w.a+w.s*t) (k*(w.b+w.m*t)))
    (all : shapes.all (verified test) = true) {w : Line} (mem : w ∈ shapes)
    {t : ℕ} (choose : Safe barred w.index t) :
    Bound (w.a+w.s*t) (7*(w.b+w.m*t)) ∧
    (Bound (w.a+w.s*t) (w.b+w.m*t) ∨ occ exceptions w.index (w.a+w.s*t) (w.b+w.m*t)) := by
  let k := splitAtIndex w.index
  have kp : 0 < k := by unfold k splitAtIndex; split_ifs <;> decide
  let r := t%k
  let u := t/k
  let z := slice w r k
  have check := List.all_eq_true.mp all w mem
  unfold verified at check
  have line := List.all_eq_true.mp check r (List.mem_range.mpr (Nat.mod_lt t kp))
  have cases : test z 7 = true ∧ (test z 1 = true ∨ z ∈ exceptions) := by
    rcases Bool.or_eq_true_iff.mp line with m|m
    · have h := choose (r,k) (of_decide_eq_true m)
      exact False.elim (h (show t%k = (t%k)%k from (Nat.mod_mod t k).symm))
    · exact ⟨(Bool.and_eq_true_iff.mp m).1,
        (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp m).2).imp_right of_decide_eq_true⟩
  have addr : r+k*u=t := Nat.mod_add_div _ _
  have eq (a s : ℕ) : a+s*r+s*k*u = a+s*t := by
    rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add,addr]
  have own : z.a+z.s*u=w.a+w.s*t := eq w.a w.s
  have cost : z.b+z.m*u=w.b+w.m*t := eq w.b w.m
  rw [← own,← cost]
  refine ⟨valid cases.1 u,?_⟩
  rcases cases.2 with cheap|hit
  · exact Or.inl (by simpa only [one_mul] using valid cheap u)
  exact Or.inr ⟨z,hit,rfl,u,rfl,rfl⟩

end CollatzConjecture.RootArmLines
namespace CollatzConjecture.RootArmLines
open Function
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem table : shapes.all (verified hit) = true := by decide +kernel

theorem arm_descent {o c i t : ℕ} (row : o%2304=2098)
    (direct : 128*c≤243*o+10 → ∃ w ∈ shapes, w.index=i ∧ o=w.a+w.s*t ∧ c=w.b+w.m*t)
    (safe : Row314GraphModularAvoid.Safe barred i t) :
    Bound o (7*c) ∧ (Bound o c ∨ occ exceptions i o c) := by
  by_cases p : 243*o+10<128*c
  · exact ⟨plain row (by omega),Or.inl (plain row p)⟩
  obtain ⟨w,mem,rfl,rfl,rfl⟩ := direct (by omega)
  exact use_checks hit_sound table mem safe

#print axioms arm_descent
end CollatzConjecture.RootArmLines
namespace CollatzConjecture.RootArmLines
open Function Row314CompFiveLocate
open ThreeHeightSixGateCertificates (value)
open Row314EnvelopeLocate (Contact)
open Row314CommonRank (parent)

def Below (o c : ℕ) : Prop :=
  (∃ i : ℕ, shortcutStep^[i] o < c) ∧
  (∃ j : ℕ, shortcutStep^[j] (9*o-1) < c)

private theorem below_iff (o c : ℕ) : Below o c ↔ Bound o c := by
  have eq : shortcutStep = T := by
    funext x
    simp only [shortcutStep,T,Nat.even_iff]
  simp only [Below,Bound,eq]

/-- No upper price, Guard, residual or Keep assumption is made.
The contact is the original selected one. Each use, including an
inherited primitive, is covered at its actual parameter. -/
theorem selected_arms {v c : ℕ} {z : Contact} (pick : Row314CompFiveLocate.pick v = some z)
    (use : Row314CompFiveGraph.Used z.index z.parameter c) :
    Below (2098+2304*v) (7*c) ∧
    (Below (2098+2304*v) c ∨ occ exceptions z.index (2098+2304*v) c) := by
  obtain ⟨w,kw,hd,form,_⟩ := Row314CompFiveLocate.pick_spec v
  obtain rfl : z=w := Option.some.inj (pick.symm.trans kw)
  rw [below_iff,below_iff]
  refine arm_descent (by omega) ?_ (selected _ _ pick)
  intro cost
  have nest := WalletRawOwnerShapes.base WalletMonotoneBatches.audit
  rcases (WalletNestedGrowth.statement nest use z.claim hd).2 with direct|growth
  · obtain ⟨l,hit,idx,owner,term⟩ := classify audit hd direct
      (by rw [form]; omega) (by rwa [form])
    exact ⟨l,hit,idx,form.symm.trans owner,term⟩
  · rw [form] at growth
    omega

/-- At the native terminal, failure of either strict descent isolates
one of the thirty-five explicitly listed affine owner/terminal pairs. -/
theorem owner_arms {h c : ℕ} (used : Row314CostedPointed.terminal h c) (five : h%8=7) :
    Below (parent h) (7*c) ∧
    (Below (parent h) c ∨ ∃ z, Row314CompFiveLocate.pick (h/8)=some z ∧
      occ exceptions z.index (parent h) c) := by
  obtain ⟨z,pick,use,_⟩ := used
  have x := selected_arms pick use
  rw [show parent h=2098+2304*(h/8) by unfold parent;omega]
  exact ⟨x.1,x.2.imp_right (fun e => ⟨z,pick,e⟩)⟩

theorem exception_count : exceptions.length = 35 := by decide +kernel
#print axioms selected_arms
#print axioms owner_arms
end CollatzConjecture.RootArmLines
