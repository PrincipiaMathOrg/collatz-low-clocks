import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.TriplingClockThreeJointFourthTree
import Collatz.Community.Ledger.TriplingClockThreeJointFourthReduction
import Collatz.Community.Ledger.TriplingClockTwoNine

/-!
# A positive dyadic germ of physical profile (2;1,4)

At the landed W36 rank, the k=2^27*j germ closes under original Below.
At EVERY class-list rank, including exact M9, k=2^61*j closes under
original Below WITHOUT assuming any new global interval certificate.
The latter funds the landed identity-rank interval at 152*38=5776 cost.
A client reinserts the W36 germ into the exact landed fourteen-profile
reduction, whose other callback domains remain explicit and unproved.
No whole profile or Collatz theorem is asserted.

Credit: findings n-076e60465a already archived a 2^33 positive germ.
The W36 2^27 ray enlarges that ray; the portable 2^61 theorem instead
removes the target-rank global interval premise. Ordinary finite-prefix
and budget arguments are classical; no literature-novelty claim is made.
Exact derivation: n-55c9297726 and the part's subsequent funded-interval
note. Existing canonical rank, interval and reduction authors are imported.
-/

/-!
Exact all-parameter ordinary shortcut traces for the 2;1,4 positive germ.
The H/O/D/I/G/R evaluator is copied from pinned TriplingTowerForkRoute;
all certified words below contain only H/O and never buy a G/R gate.
Theorems use the ACTUAL imported shortcutStep, not a semantic assumption.
Prior work already supplied the k=0 mod2^33 positive ray; this candidate
k=0 mod2^27 enlarges that ray and is not claimed as its first discovery.
This does not close other parameter classes, the whole profile or Collatz.
-/
namespace CollatzConjecture.TriplingClockTwoPositiveGerm
open Function
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Form := ℕ × ℕ
def value (x : Form) (j : ℕ) : ℕ := x.1+x.2*j

def stepForm (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

def follow (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (stepForm afford x op).bind (fun y => follow afford y rest)


private theorem affine_linear (k b t a s J L e f : ℕ)
    (h : J*b+e=L*a+f) (h' : J*t=L*s) :
    J*(b+t*k)+e=L*(a+s*k)+f := by
  nlinarith only [h,congrArg (fun v : ℕ => v*k) h']

/-- A checked H or O affine step is one actual shortcut step for every j. -/
theorem ordinary_step {x y : Form} {op : ℕ} (ordinary : op=1 ∨ op=2)
    (checked : stepForm (fun _ => false) x op=some y) (j : ℕ) :
    shortcutStep (value x j)=value y j := by
  obtain ⟨a,s⟩ := x
  rcases ordinary with rfl|rfl
  · simp only [stepForm] at checked
    split at checked
    · rename_i hm
      simp only [Option.some.injEq] at checked
      subst y
      have he : Even (a+s*j) := by
        rw [Nat.even_iff]
        simp [Nat.add_mod,Nat.mul_mod,hm.1,hm.2]
      have eqn := affine_linear j (a/2) (s/2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero,Nat.one_mul] at eqn
      change shortcutStep (a+s*j)=a/2+s/2*j
      rw [shortcutStep,if_pos he]
      omega
    · contradiction
  · simp only [stepForm] at checked
    split at checked
    · rename_i hm
      simp only [Option.some.injEq] at checked
      subst y
      have he : ¬Even (a+s*j) := by
        rw [Nat.even_iff]
        simp [Nat.add_mod,Nat.mul_mod,hm.1,hm.2]
      have eqn := affine_linear j ((3*a+1)/2) (3*s/2) a s 2 3 0 1 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      change shortcutStep (a+s*j)=(3*a+1)/2+(3*s/2)*j
      rw [shortcutStep,if_neg he]
      omega
    · contradiction

/-- An ordinary checked word gives an actual iterate equality for every j. -/
theorem follow_iterate (w : List ℕ) : ∀ (x y : Form),
    (∀ op ∈ w, op=1 ∨ op=2) →
    follow (fun _ => false) x w=some y → ∀ j : ℕ,
    shortcutStep^[w.length] (value x j)=value y j := by
  induction w with
  | nil =>
    intro x y _ checked j
    have eq : x=y := by simpa only [follow,Option.some.injEq] using checked
    subst y
    rfl
  | cons op rest ih =>
    intro x y ordinary checked j
    have first : op=1 ∨ op=2 := ordinary op (by simp)
    have tail : ∀ q ∈ rest, q=1 ∨ q=2 := by
      intro q hq
      exact ordinary q (by simp [hq])
    rw [follow] at checked
    cases hs : stepForm (fun _ => false) x op with
    | none => simp [hs] at checked
    | some z =>
      have rest_checked : follow (fun _ => false) z rest=some y := by
        simpa only [hs,Option.bind_some] using checked
      rw [List.length_cons,iterate_succ_apply,ordinary_step first hs j]
      exact ih z y tail rest_checked j

def ordinaryOnly (w : List ℕ) : Bool := w.all (fun op => decide (op=1 ∨ op=2))
theorem ordinaryOnly_sound {w : List ℕ} (h : ordinaryOnly w=true) :
    ∀ op ∈ w, op=1 ∨ op=2 := by
  intro op member
  exact of_decide_eq_true (List.all_eq_true.mp h op member)

def uWord : List ℕ := [2,1,1,1,2,1,2,1,2,1,2,1,2,1]
def vWord : List ℕ := [2,1,1,1,2,2,1,1,2,2,1,2,1,1,2,1,1,1,2,1,2,1,2,1,2,1,2,1]

theorem u_only : ordinaryOnly uWord=true := by decide +kernel
theorem v_only : ordinaryOnly vWord=true := by decide +kernel

theorem u_checked : follow (fun _ => false) (5,72*2^27) uWord=some (1,429981696) := by
  decide +kernel

theorem v_checked : follow (fun _ => false) (101,1458*2^27) vWord=some (1,387420489) := by
  decide +kernel

theorem u_iterate (j : ℕ) :
    shortcutStep^[14] (5+72*(2^27*j))=1+429981696*j := by
  have h := follow_iterate uWord (5,72*2^27) (1,429981696)
    (ordinaryOnly_sound u_only) u_checked j
  simpa only [uWord,List.length_cons,List.length_nil,value,Nat.mul_assoc] using h

theorem v_iterate (j : ℕ) :
    shortcutStep^[28] (101+1458*(2^27*j))=1+387420489*j := by
  have h := follow_iterate vWord (101,1458*2^27) (1,387420489)
    (ordinaryOnly_sound v_only) v_checked j
  simpa only [vWord,List.length_cons,List.length_nil,value,Nat.mul_assoc] using h

theorem u_budget (j : ℕ) (hj : 1≤j) :
    38*(1+429981696*j) < 10+144*(2^27*j) := by
  norm_num at *
  omega

theorem v_budget (j : ℕ) (hj : 1≤j) :
    38*(1+387420489*j) < 10+144*(2^27*j) := by
  norm_num at *
  omega

/-- Logical invariance along actual ordinary iterates; no tripling gate. -/
theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x=y) : P x↔P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem zero_pair_label {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n)) :
    P 5↔P 101 := by
  have hu : shortcutStep^[14] 5=1 := by simpa using u_iterate 0
  have hv : shortcutStep^[28] 101=1 := by simpa using v_iterate 0
  exact (iterate_label hp hu).trans (iterate_label hp hv).symm

#print axioms ordinary_step
#print axioms follow_iterate
#print axioms u_checked
#print axioms v_checked
#print axioms u_iterate
#print axioms v_iterate
#print axioms u_budget
#print axioms v_budget
#print axioms zero_pair_label
#check @u_iterate
#check @v_iterate
end CollatzConjecture.TriplingClockTwoPositiveGerm


/-! Genuine ordinary bridges and an explicitly conditional interval consumer.
All dynamics are the actual shortcutStep. No tripling gate is purchased.
The common38-interval remains an explicit hypothesis of the final consumers.
-/
namespace CollatzConjecture.TriplingClockTwoPositiveGerm
open Function
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem label_iterate {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n))
    (x q : ℕ) : P x↔P (shortcutStep^[q] x) := iterate_label hp rfl

theorem parent_step (k : ℕ) : shortcutStep (10+144*k)=5+72*k := by
  have even : Even (10+144*k) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,if_pos even]
  omega

theorem upper_bridge_checked :
    follow (fun _ => false) (89,1296) [2,1,2]=some (101,1458) := by decide +kernel

theorem upper_bridge (k : ℕ) :
    shortcutStep^[3] (9*(10+144*k)-1)=101+1458*k := by
  have ordinary : ∀ op ∈ ([2,1,2] : List ℕ), op=1 ∨ op=2 :=
    ordinaryOnly_sound (by decide +kernel)
  have h := follow_iterate [2,1,2] (89,1296) (101,1458) ordinary upper_bridge_checked k
  have eq : 9*(10+144*k)-1=89+1296*k := by omega
  rw [eq]
  simpa only [List.length_cons,List.length_nil,value] using h

/-- Transport a germ comparison to its actual original parent, for any k. -/
theorem physical_of_germ {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n))
    (k : ℕ) (germ : P (5+72*k)↔P (101+1458*k)) :
    P (10+144*k)↔P (9*(10+144*k)-1) := by
  have lower : P (10+144*k)↔P (5+72*k) := by
    simpa only [parent_step] using hp (10+144*k)
  have upper := iterate_label hp (upper_bridge k)
  exact lower.trans (germ.trans upper.symm)

/-- Every j on the2^27 ray closes from the original-parent common interval.
No assertion that the interval hypothesis is established is made here. -/
theorem germ_of_interval {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n))
    (V : ℕ → ℕ) (j : ℕ)
    (budget : 10+144*(2^27*j)≤V (10+144*(2^27*j)))
    (interval : ∀ n : ℕ, 0<n → 38*n<V (10+144*(2^27*j)) → (P n↔P 1)) :
    P (5+72*(2^27*j))↔P (101+1458*(2^27*j)) := by
  rcases Nat.eq_zero_or_pos j with zero|positive
  · subst j
    simpa using zero_pair_label hp
  · have lu := iterate_label hp (u_iterate j)
    have lv := iterate_label hp (v_iterate j)
    have iu := interval (1+429981696*j) (by omega)
      ((u_budget j positive).trans_le budget)
    have iv := interval (1+387420489*j) (by omega)
      ((v_budget j positive).trans_le budget)
    exact lu.trans (iu.trans (iv.symm.trans lv.symm))

theorem callback_of_interval {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n))
    (V : ℕ → ℕ) (j : ℕ)
    (budget : 10+144*(2^27*j)≤V (10+144*(2^27*j)))
    (interval : ∀ n : ℕ, 0<n → 38*n<V (10+144*(2^27*j)) → (P n↔P 1)) :
    P (10+144*(2^27*j))↔P (9*(10+144*(2^27*j))-1) :=
  physical_of_germ hp (2^27*j) (germ_of_interval hp V j budget interval)

#print axioms label_iterate
#print axioms parent_step
#print axioms upper_bridge_checked
#print axioms upper_bridge
#print axioms physical_of_germ
#print axioms germ_of_interval
#print axioms callback_of_interval
#check @germ_of_interval
#check @callback_of_interval
end CollatzConjecture.TriplingClockTwoPositiveGerm


/-! Exact natural-number coordinates of the physical2;1,4 shape.
The hypotheses determine the entire progression, with no bound or sampling.
This module preserves the earlier trace/bridge files and supplies no rank,
interval, global reduction or native-acceptance assertion.
-/
namespace CollatzConjecture.TriplingClockTwoPositiveGerm
set_option maxHeartbeats 4000000

private theorem cancel_eight_mod9 {q : ℕ} (h : (5+8*q)%9=5) : q%9=0 := by
  omega

theorem coordinates214 {u v : ℕ} (admit : (2*u)%9=1)
    (odd : Odd v) (shape : 81*u=1+4*v) :
    ∃ k : ℕ, u=5+72*k ∧ v=101+1458*k := by
  have vo : v%2=1 := Nat.odd_iff.mp odd
  have veq : v=1+2*(v/2) := by
    simpa only [vo] using (Nat.mod_add_div v 2).symm
  have shape8 : 81*u=5+8*(v/2) := by
    calc
      81*u = 1+4*v := shape
      _ = 1+4*(1+2*(v/2)) := congrArg (fun n => 1+4*n) veq
      _ = 5+8*(v/2) := by ring
  have u8 : u%8=5 := by
    have h := congrArg (fun n : ℕ => n%8) shape8
    norm_num [Nat.add_mod,Nat.mul_mod] at h
    exact h
  have u9 : u%9=5 := by
    have h : (5*(2*u))%9=5 := by
      rw [Nat.mul_mod,admit]
    rw [show 5*(2*u)=10*u by ring] at h
    norm_num [Nat.mul_mod] at h
    exact h
  have ue : u=5+8*(u/8) := by
    simpa only [u8] using (Nat.mod_add_div u 8).symm
  have q9 : (u/8)%9=0 := by
    apply cancel_eight_mod9
    rw [←ue]
    exact u9
  have qe : u/8=9*((u/8)/9) := by
    simpa only [q9,zero_add] using (Nat.mod_add_div (u/8) 9).symm
  have hu : u=5+72*((u/8)/9) := by
    calc
      u = 5+8*(u/8) := ue
      _ = 5+8*(9*((u/8)/9)) := congrArg (fun n => 5+8*n) qe
      _ = 5+72*((u/8)/9) := by ring
  refine ⟨(u/8)/9,hu,?_⟩
  have relation : 1+4*v=1+4*(101+1458*((u/8)/9)) := by
    calc
      1+4*v = 81*u := shape.symm
      _ = 81*(5+72*((u/8)/9)) := congrArg (fun n => 81*n) hu
      _ = 1+4*(101+1458*((u/8)/9)) := by ring
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<4)) (Nat.add_left_cancel relation)

#print axioms coordinates214
#check @coordinates214
end CollatzConjecture.TriplingClockTwoPositiveGerm


/-!
Longer genuine ordinary traces on the 2^61 parameter ray. The larger5776
cost is152*38, for the root's separate funded interval/rank transfer.
This module proves exact actual shortcutStep iterates and integer bounds;
it assumes no rank, gate, Below, global interval or M9 certificate.
The earlier2^33 ray and existing2^27 trace files retain their credit/scope.
-/
namespace CollatzConjecture.TriplingClockTwoPositiveGerm
open Function
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def uPortableWord : List ℕ := [2,1,1,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1]
def vPortableWord : List ℕ := [2,1,1,1,2,2,1,1,2,2,1,2,1,1,2,1,1,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1]

theorem u_portable_only : ordinaryOnly uPortableWord=true := by decide +kernel
theorem v_portable_only : ordinaryOnly vPortableWord=true := by decide +kernel

theorem u_portable_checked :
    follow (fun _ => false) (5,72*2^61) uPortableWord=some (1,55527906308456448) := by
  decide +kernel

theorem v_portable_checked :
    follow (fun _ => false) (101,1458*2^61) vPortableWord=some (1,50031545098999707) := by
  decide +kernel

theorem u_portable_iterate (j : ℕ) :
    shortcutStep^[48] (5+72*(2^61*j))=1+55527906308456448*j := by
  have h := follow_iterate uPortableWord (5,72*2^61) (1,55527906308456448)
    (ordinaryOnly_sound u_portable_only) u_portable_checked j
  simpa only [uPortableWord,List.length_cons,List.length_nil,value,Nat.mul_assoc] using h

theorem v_portable_iterate (j : ℕ) :
    shortcutStep^[62] (101+1458*(2^61*j))=1+50031545098999707*j := by
  have h := follow_iterate vPortableWord (101,1458*2^61) (1,50031545098999707)
    (ordinaryOnly_sound v_portable_only) v_portable_checked j
  simpa only [vPortableWord,List.length_cons,List.length_nil,value,Nat.mul_assoc] using h

theorem u_portable_budget (j : ℕ) (hj : 1≤j) :
    5776*(1+55527906308456448*j) < 10+144*(2^61*j) := by
  norm_num at *
  omega

theorem v_portable_budget (j : ℕ) (hj : 1≤j) :
    5776*(1+50031545098999707*j) < 10+144*(2^61*j) := by
  norm_num at *
  omega

#print axioms u_portable_checked
#print axioms v_portable_checked
#print axioms u_portable_iterate
#print axioms v_portable_iterate
#print axioms u_portable_budget
#print axioms v_portable_budget
#check @u_portable_iterate
#check @v_portable_iterate
end CollatzConjecture.TriplingClockTwoPositiveGerm

namespace CollatzConjecture.TriplingClockTwoPositiveGerm

/-! The accepted cover is used only at the comparison's original parent.
The W36 client has no new cover premise. The proposed M9 client keeps its
not-yet-landed global interval certificate explicit. No full profile closes.
-/

private theorem self_le_rank (bl : List (ℕ × ℕ)) (n : ℕ) :
    n ≤ TriplingChargedClassRank.rank bl n := by
  unfold TriplingChargedClassRank.rank
  split <;> omega

/-- The positive germ works at every class-list rank with an accepted cover. -/
theorem positive_germ_of_cover {bl : List (ℕ × ℕ)}
    {t : TriplingLowClockTree.NCover}
    (checked : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P
      (10 + 144 * (2^27 * j))) :
    P (5 + 72 * (2^27 * j)) ↔ P (101 + 1458 * (2^27 * j)) := by
  apply germ_of_interval hp (TriplingChargedClassRank.rank bl) j (self_le_rank bl _)
  intro n pos fee
  exact TriplingChargedClassRank.interval_of checked hp
    (TriplingChargedClassRank.prices bl) below pos fee

/-- The actual physical tripling callback on the same positive germ. -/
theorem positive_callback_of_cover {bl : List (ℕ × ℕ)}
    {t : TriplingLowClockTree.NCover}
    (checked : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P
      (10 + 144 * (2^27 * j))) :
    P (10 + 144 * (2^27 * j)) ↔ P (9 * (10 + 144 * (2^27 * j)) - 1) :=
  physical_of_germ hp (2^27 * j) (positive_germ_of_cover checked hp j below)

/-- A complete germ at the actual landed 36-class rank, with original Below. -/
theorem positive_germ_w36 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith TriplingClockThreeJointFourthTree.rank P
      (10 + 144 * (2^27 * j))) :
    P (5 + 72 * (2^27 * j)) ↔ P (101 + 1458 * (2^27 * j)) :=
  positive_germ_of_cover TriplingClockThreeJointFourthTree.certificate hp j below

theorem positive_callback_w36 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith TriplingClockThreeJointFourthTree.rank P
      (10 + 144 * (2^27 * j))) :
    P (10 + 144 * (2^27 * j)) ↔ P (9 * (10 + 144 * (2^27 * j)) - 1) :=
  positive_callback_of_cover TriplingClockThreeJointFourthTree.certificate hp j below

theorem positive_germ_w36_of_dvd {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ} (hk : 2^27 ∣ k)
    (below : TriplingAgreementBelowWith TriplingClockThreeJointFourthTree.rank P
      (10 + 144 * k)) : P (5 + 72 * k) ↔ P (101 + 1458 * k) := by
  obtain ⟨j, rfl⟩ := hk
  exact positive_germ_w36 hp j below

theorem positive_callback_w36_of_dvd {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ} (hk : 2^27 ∣ k)
    (below : TriplingAgreementBelowWith TriplingClockThreeJointFourthTree.rank P
      (10 + 144 * k)) : P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  obtain ⟨j, rfl⟩ := hk
  exact positive_callback_w36 hp j below

/-- Exact M9 client. Its global cover certificate remains an explicit premise. -/
theorem positive_germ_m9_with_cover {t : TriplingLowClockTree.NCover}
    (checked : TriplingChargedClassRank.gSafe TriplingClockTwoNine.marks
      38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith
      (TriplingChargedClassRank.rank TriplingClockTwoNine.marks) P
      (10 + 144 * (2^27 * j))) :
    P (5 + 72 * (2^27 * j)) ↔ P (101 + 1458 * (2^27 * j)) :=
  positive_germ_of_cover checked hp j below

theorem positive_callback_m9_with_cover {t : TriplingLowClockTree.NCover}
    (checked : TriplingChargedClassRank.gSafe TriplingClockTwoNine.marks
      38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith
      (TriplingChargedClassRank.rank TriplingClockTwoNine.marks) P
      (10 + 144 * (2^27 * j))) :
    P (10 + 144 * (2^27 * j)) ↔ P (9 * (10 + 144 * (2^27 * j)) - 1) :=
  positive_callback_of_cover checked hp j below

#print axioms positive_germ_of_cover
#print axioms positive_callback_of_cover
#print axioms positive_germ_w36
#print axioms positive_callback_w36
#print axioms positive_germ_w36_of_dvd
#print axioms positive_callback_w36_of_dvd
#print axioms positive_germ_m9_with_cover
#print axioms positive_callback_m9_with_cover
end CollatzConjecture.TriplingClockTwoPositiveGerm

namespace CollatzConjecture.TriplingClockTwoPositiveGerm

/-- Fund the landed identity-rank interval from the ORIGINAL Below wallet.
The auxiliary identity Below is derived; no new induction is assumed. -/
theorem interval_of_rank_cap {P : ℕ → Prop} {W : ℕ → ℕ} {C B n : ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (cap : ∀ c, W c ≤ C*c)
    (below : TriplingAgreementBelowWith W P B) (pos : 0<n)
    (fee : C*(38*n)<W B) : P n ↔ P 1 := by
  have restricted : TriplingAgreementBelowWith id P (38*n+1) := by
    intro c pc ac hc
    have bound : c≤38*n := by change c<38*n+1 at hc; omega
    exact below c pc ac
      ((cap c).trans_lt ((Nat.mul_le_mul_left C bound).trans_lt fee))
  exact TriplingClockThreeJointFourthTree.interval (V:=id) (B:=38*n+1) hp
    (fun _ _ _ => le_rfl) restricted pos (by change 38*n<38*n+1; omega)

private theorem rank_cap (bl : List (ℕ × ℕ)) (n : ℕ) :
    TriplingChargedClassRank.rank bl n ≤ 152*n := by
  unfold TriplingChargedClassRank.rank
  split <;> omega

/-- Every class-list rank has a 5776-interval under its ORIGINAL Below.
No new global interval certificate at the target mask is assumed. -/
theorem funded_interval {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {B n : ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P B)
    (pos : 0<n) (fee : 5776*n<TriplingChargedClassRank.rank bl B) :
    P n ↔ P 1 := by
  apply interval_of_rank_cap hp (rank_cap bl) below pos
  simpa only [← Nat.mul_assoc, show (152:ℕ)*38=5776 by decide] using fee

/-- All cofactors of the 2^61 positive germ close at EVERY class-list rank,
without assuming an interval certificate for that class list. -/
theorem positive_germ_any_class_rank (bl : List (ℕ × ℕ)) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P
      (10+144*(2^61*j))) :
    P (5+72*(2^61*j)) ↔ P (101+1458*(2^61*j)) := by
  rcases Nat.eq_zero_or_pos j with zero|positive
  · subst j
    simpa using zero_pair_label hp
  · have lu := iterate_label hp (u_portable_iterate j)
    have lv := iterate_label hp (v_portable_iterate j)
    have iu := funded_interval hp below (by omega : 0<1+55527906308456448*j)
      ((u_portable_budget j positive).trans_le (self_le_rank bl _))
    have iv := funded_interval hp below (by omega : 0<1+50031545098999707*j)
      ((v_portable_budget j positive).trans_le (self_le_rank bl _))
    exact lu.trans (iu.trans (iv.symm.trans lv.symm))

theorem positive_callback_any_class_rank (bl : List (ℕ × ℕ)) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P
      (10+144*(2^61*j))) :
    P (10+144*(2^61*j)) ↔ P (9*(10+144*(2^61*j))-1) :=
  physical_of_germ hp (2^61*j) (positive_germ_any_class_rank bl hp j below)

theorem positive_germ_any_class_rank_of_dvd (bl : List (ℕ × ℕ)) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ} (hk : 2^61 ∣ k)
    (below : TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P
      (10+144*k)) : P (5+72*k) ↔ P (101+1458*k) := by
  obtain ⟨j, rfl⟩ := hk
  exact positive_germ_any_class_rank bl hp j below

/-- Exact M9 germ, without assuming a new M9 global interval. -/
theorem positive_germ_m9 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith
      (TriplingChargedClassRank.rank TriplingClockTwoNine.marks) P
      (10+144*(2^61*j))) :
    P (5+72*(2^61*j)) ↔ P (101+1458*(2^61*j)) :=
  positive_germ_any_class_rank TriplingClockTwoNine.marks hp j below

theorem positive_callback_m9 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith
      (TriplingChargedClassRank.rank TriplingClockTwoNine.marks) P
      (10+144*(2^61*j))) :
    P (10+144*(2^61*j)) ↔ P (9*(10+144*(2^61*j))-1) :=
  positive_callback_any_class_rank TriplingClockTwoNine.marks hp j below

#print axioms interval_of_rank_cap
#print axioms funded_interval
#print axioms positive_germ_any_class_rank
#print axioms positive_callback_any_class_rank
#print axioms positive_germ_any_class_rank_of_dvd
#print axioms positive_germ_m9
#print axioms positive_callback_m9
end CollatzConjecture.TriplingClockTwoPositiveGerm

namespace CollatzConjecture.TriplingClockTwoPositiveGerm

/-- The current fourteen-profile callback with the proved positive germ removed.
The predicate on the parameter is used only on physical (2;1,4) inputs. -/
def RemainingOutsidePositiveGerm (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ,
    TriplingClockThreeJointFourthReduction.Profile g d D →
    TriplingClockThreeJointFourthTree.Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith TriplingClockThreeJointFourthTree.rank P (2^d*u) →
    ¬(g=2 ∧ d=1 ∧ D=4 ∧ 2^27 ∣ (u-5)/72) → (P u ↔ P v)

/-- Reinsert the proved germ into the exact landed reduction's callback. -/
theorem remaining_of_outside_positive_germ {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : RemainingOutsidePositiveGerm P) :
    TriplingClockThreeJointFourthReduction.Remaining P := by
  intro d D g u v profile free adm ou ov shape below
  by_cases covered : g=2 ∧ d=1 ∧ D=4 ∧ 2^27 ∣ (u-5)/72
  · obtain ⟨rfl, rfl, rfl, hk⟩ := covered
    have admit : (2*u)%9=1 := by simpa only [pow_one] using adm
    have shaped : 81*u=1+4*v := by
      simpa only [show (3:ℕ)^4=81 by decide, show (2:ℕ)^2=4 by decide] using shape
    obtain ⟨k, rfl, rfl⟩ := coordinates214 admit ov shaped
    have quotient : (5+72*k-5)/72=k := by omega
    rw [quotient] at hk
    have parent : 2^1*(5+72*k)=10+144*k := by ring
    rw [parent] at below
    exact positive_germ_w36_of_dvd hp hk below
  · exact low d D g u v profile free adm ou ov shape below covered

/-- The existing common-rank reduction now needs comparisons only outside
the proved germ. All other physical callbacks remain explicit hypotheses. -/
theorem collatz_of_outside_positive_germ
    (low : RemainingOutsidePositiveGerm ReachesOne) (n : ℕ) (pos : 0<n) :
    ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingClockThreeJointFourthReduction.collatz
    (remaining_of_outside_positive_germ hp low) n pos

#print axioms coordinates214
#print axioms remaining_of_outside_positive_germ
#print axioms collatz_of_outside_positive_germ
end CollatzConjecture.TriplingClockTwoPositiveGerm
