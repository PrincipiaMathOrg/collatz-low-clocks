import Collatz.Community.Ledger.SeparatePilotLifts
import Collatz.Community.Ledger.CommonRankMixedCentre

namespace CollatzConjecture.ExactGateNinetySeven
open Function SeparatePilotLifts CommonRankParentTail
open private locate lift lift_upper cycle from Collatz.Community.Ledger.SeparatePilotLifts
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096

def a (t : ℕ) := 1843+66*t
def B (t : ℕ) := 2^(a t)-centre 97

theorem location97 {z : ℕ} (res : z%9=2) : Location (parent 97 732 z) :=
  locate res (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row97_iff {z : ℕ} (positive : 0<z) :
    (parent 97 732 z)%288=244 ↔ z%9=2 := by
  constructor
  · intro place
    have big : centre 97 ≤ 2^732 := by decide +kernel
    have sz:=Nat.le_mul_of_pos_right (2^732) positive
    have f : parent 97 732 z+centre 97=2^732*z := Nat.sub_add_cancel (big.trans sz)
    have md := congrArg (fun x : ℕ => x%9) f
    change (parent 97 732 z+centre 97)%9=(2^732*z)%9 at md
    rw [Nat.add_mod,Nat.mul_mod,show centre 97%9=1 by decide +kernel,
      show (2:ℕ)^732%9=1 by decide +kernel] at md
    clear f big sz
    generalize parent 97 732 z=B at md place
    omega
  · intro res
    obtain ⟨i,eq,_⟩:=location97 res
    omega

theorem power97_iff {a : ℕ} (large : 732≤a) :
    (2^a-centre 97)%288=244 ↔ a%6=1 := by
  have f : 2^a=2^732*2^(a-732) := by rw [←pow_add,Nat.add_sub_of_le large]
  rw [f];change (parent 97 732 (2^(a-732)))%288=244 ↔ _
  rw [row97_iff (Nat.two_pow_pos _),cycle]
  have small : (a-732)%6<6 := Nat.mod_lt _ (by decide)
  interval_cases h : (a-732)%6 <;> norm_num <;> omega

theorem values97 {z : ℕ} (positive : 0<z) :
    shortcutStep^[99] (parent 97 732 z)=3*2^(732-99)*z-1 ∧
    shortcutStep^[732] (9*parent 97 732 z-1)=9*3^401*z-17 := by
  have low:=lift (m:=97) (J:=732) (j:=99) (p:=3) (y:=3*2^(732-99)-1)
    (by decide +kernel) (by decide) positive (by decide +kernel) (by decide +kernel)
  have hi:=lift_upper (m:=97) (J:=732) (p:=3^401) (y:=9*3^401-17)
    (by decide +kernel) positive (by decide +kernel) (by decide +kernel)
  have compact (u c : ℕ) (le : c≤u) : u-c+u*(z-1)=u*z-c := by
    have f : u*z=u*(z-1)+u := by
      calc _ = u*((z-1)+1) := congrArg (fun g : ℕ => u*g) (by omega)
           _ = _ := by ring
    omega
  exact ⟨low.trans (compact _ _ (by decide +kernel)),hi.trans (compact _ _ (by decide +kernel))⟩


/-- On the whole positive dyadic cylinder, the discounted price buys both endpoints. -/
theorem purchases {z : ℕ} (pos : 0<z) :
    (0<shortcutStep^[99] (parent 97 732 z) ∧
      (budget/152)*shortcutStep^[99] (parent 97 732 z) ≤ 81000*parent 97 732 z) ∧
    (0<shortcutStep^[732] (9*parent 97 732 z-1) ∧
      (budget/152)*shortcutStep^[732] (9*parent 97 732 z-1) ≤ 81000*parent 97 732 z) := by
  obtain ⟨lo,hi⟩:=values97 pos
  rw [lo,hi]
  change (0<106932201975520200436902459508600577927185043138638123372949824638264261731453376246232331515250892182311929130631118921344266516907236828084046749680989395037156125180318709767567363880779776*z-1 ∧ 953032929932501784259960242176000*(106932201975520200436902459508600577927185043138638123372949824638264261731453376246232331515250892182311929130631118921344266516907236828084046749680989395037156125180318709767567363880779776*z-1) ≤ 81000*(22592111669665739975592870737637022906810831294812620197467215446901550642889587999246991367961839975767182923986271972624986374927027127581012424707895568851446368731861728964581056579941628221790058875830676242925879296*z-211275100038038233582783867564)) ∧
    (0<1904871359336939794236535332550239497845714639545257525597523026650076309892739222227641060295072622270183713040284609620407104412939263300741917280272451939754927703741528456195968650020376027*z-17 ∧ 953032929932501784259960242176000*(1904871359336939794236535332550239497845714639545257525597523026650076309892739222227641060295072622270183713040284609620407104412939263300741917280272451939754927703741528456195968650020376027*z-17) ≤ 81000*(22592111669665739975592870737637022906810831294812620197467215446901550642889587999246991367961839975767182923986271972624986374927027127581012424707895568851446368731861728964581056579941628221790058875830676242925879296*z-211275100038038233582783867564))
  omega

theorem form (t : ℕ) : B t=parent 97 732 (2^(a t-732)) := by
  unfold B parent
  rw [←pow_add,Nat.add_sub_of_le (by unfold a;omega : 732≤a t)]

theorem cofactor (t : ℕ) : 2^(a t-732)%9=2 := by
  rw [cycle,show (a t-732)%6=1 by unfold a;omega]
  decide

theorem values (t : ℕ) :
    shortcutStep^[99] (B t)=3*2^(a t-99)-1 ∧
    shortcutStep^[732] (9*B t-1)=9*3^401*2^(a t-732)-17 := by
  rw [form]
  obtain ⟨l,r⟩:=values97 (Nat.two_pow_pos (a t-732))
  rw [Nat.mul_assoc,←pow_add,show (732-99)+(a t-732)=a t-99 by unfold a;omega] at l
  exact ⟨l,r⟩

theorem no_meeting (t j : ℕ) (limit : j≤a t) :
    shortcutStep^[j] (B t) ≠ shortcutStep^[j] (9*B t-1) := by
  let k:=101+6*t
  have eq : a t=11*k+732 := by dsimp [a,k];omega
  have lo : shortcutStep^[a t] (B t)=3^(a t-99)*3-1 := by
    conv_lhs => rw [show a t=(a t-99)+99 by unfold a;omega,iterate_add_apply,(values t).1,
      Nat.mul_comm 3,run _ _ (by decide)]
  have hi : shortcutStep^[a t] (9*B t-1)=2187^k*(9*3^401)-17 := by
    conv_lhs => rw [eq,iterate_add_apply,(values t).2,show a t-732=11*k by omega,
      Nat.mul_comm (9*3^401),blocks _ _ (by decide +kernel)]
  intro hit
  obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le limit
  have same : shortcutStep^[a t] (B t)=shortcutStep^[a t] (9*B t-1) := by
    rw [show a t=r+j by omega,iterate_add_apply,iterate_add_apply,hit]
  rw [lo,hi] at same
  have pl:=Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=a t-99)
  have pr:=Nat.pow_pos (by decide : 0<(2187:ℕ)) (n:=k)
  omega

theorem floor (t j : ℕ) (limit : j≤a t) : B t≤2^99*shortcutStep^[j] (B t) := by
  by_cases h : j≤99
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
  obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le (show 99≤j by omega)
  have rem : r≤a t-99 := by omega
  let u:=3*2^(a t-99-r)
  have pu : 0<u := by dsimp [u];positivity
  have split : 3*2^(a t-99)=2^r*u := by
    have eq : (2:ℕ)^r*2^(a t-99-r)=2^(a t-99) := by rw [←pow_add,Nat.add_sub_of_le rem]
    dsimp [u];rw [←eq];ring
  have out : shortcutStep^[j] (B t)=3^r*u-1 := by
    rw [show j=r+99 by omega,iterate_add_apply,(values t).1,split,run _ _ pu]
  have inc:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) r)
  apply (minimum (B t) 99).trans
  apply Nat.mul_le_mul_left _
  rw [(values t).1,split,out];omega


theorem large (t : ℕ) : 2^99*2<B t := by
  have h:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 120≤a t by unfold a;omega)
  unfold B centre;omega

theorem limit (t : ℕ) : max 768 (B t).log2≤a t := by
  have h:=large t
  have pr:=Nat.two_pow_pos (a t)
  have log : (B t).log2<a t := (Nat.log2_lt (by omega : B t≠0)).mpr (by unfold B centre;omega)
  exact max_le (by unfold a;omega) log.le

#print axioms location97
#print axioms values
#print axioms purchases
#print axioms no_meeting
#print axioms floor
end CollatzConjecture.ExactGateNinetySeven
