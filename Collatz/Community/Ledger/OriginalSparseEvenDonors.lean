import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.OriginalSparseEvenCriterion
import Collatz.Community.Ledger.Row224HeightThreeDAG
namespace CollatzConjecture.OriginalSparseEvenDonors
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open OriginalSparseEvenCriterion (gate Keep)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
structure Sheet where
  buyer : Form
  donor : Form
  lowerClock : ℕ
  upperClock : ℕ
deriving DecidableEq
def phys (r : Form) : Form:=⟨10+288*r.constant,288*r.slope⟩
private theorem phys_value (r : Form) (t : ℕ) : value (phys r) t=gate (value r t) :=by
  unfold value phys gate;ring
def book : List Sheet :=[
⟨⟨319962,559872⟩,⟨299626,524288⟩,16,24⟩,
⟨⟨476890,1679616⟩,⟨297720,1048576⟩,17,25⟩,
⟨⟨1266394,5038848⟩,⟨1054138,4194304⟩,19,27⟩,
⟨⟨1978842,5038848⟩,⟨1647175,4194304⟩,19,27⟩,
⟨⟨2453722,5038848⟩,⟨2042462,4194304⟩,19,27⟩,
⟨⟨2674906,5038848⟩,⟨1113287,2097152⟩,18,26⟩,
⟨⟨4234714,5038848⟩,⟨1762474,2097152⟩,18,26⟩,
⟨⟨4336858,5038848⟩,⟨1804986,2097152⟩,18,26⟩,
⟨⟨4485850,5038848⟩,⟨3733992,4194304⟩,19,27⟩,
⟨⟨725722,15116544⟩,⟨201362,4194304⟩,19,27⟩,
⟨⟨1288666,15116544⟩,⟨715118,8388608⟩,20,28⟩,
⟨⟨3036378,15116544⟩,⟨1684974,8388608⟩,20,28⟩,
⟨⟨6225370,15116544⟩,⟨3454638,8388608⟩,20,28⟩,
⟨⟨6656218,15116544⟩,⟨3693728,8388608⟩,20,28⟩,
⟨⟨9579994,15116544⟩,⟨5316216,8388608⟩,20,28⟩]
def test (s : Sheet):=decide (s.buyer.constant<s.buyer.slope ∧
    s.donor.constant<s.buyer.constant ∧ s.donor.slope ≤ s.buyer.slope ∧
    2^5∣(phys s.buyer).slope ∧ 2^s.lowerClock∣(phys s.donor).slope ∧
    2^13∣(upper (phys s.buyer)).slope ∧ 2^s.upperClock∣(upper (phys s.donor)).slope ∧
    endpoint (phys s.buyer) 5=endpoint (phys s.donor) s.lowerClock ∧
    endpoint (upper (phys s.buyer)) 13=endpoint (upper (phys s.donor)) s.upperClock)
theorem checked : book.all test=true :=by decide_cbv
theorem contacts {s : Sheet} (listed : s∈book) (t : ℕ) :
    value s.donor t<value s.buyer t ∧
    shortcutStep^[5] (gate (value s.buyer t))=shortcutStep^[s.lowerClock] (gate (value s.donor t)) ∧
    shortcutStep^[13] (9*gate (value s.buyer t)-1)=shortcutStep^[s.upperClock] (9*gate (value s.donor t)-1) :=by
  obtain ⟨_,l,sl,div1,div2,div3,div4,el,eu⟩:=of_decide_eq_true (List.all_eq_true.mp checked _ listed)
  have z1:=endpoint_value (phys s.buyer) 5 t div1
  have z2:=endpoint_value (phys s.donor) s.lowerClock t div2
  have z3:=endpoint_value (upper (phys s.buyer)) 13 t div3
  have z4:=endpoint_value (upper (phys s.donor)) s.upperClock t div4
  have bp : 0<(phys s.buyer).constant :=by change 0<10+288*_ ;omega
  have dp : 0<(phys s.donor).constant :=by change 0<10+288*_ ;omega
  rw [upper_value _ _ bp,phys_value,eu] at z3
  rw [upper_value _ _ dp,phys_value] at z4
  rw [phys_value,el] at z1
  rw [phys_value] at z2
  exact ⟨Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right t sl),z1.trans z2.symm,z3.trans z4.symm⟩

def covered (k : ℕ):=book.any (fun s=>k%s.buyer.slope==s.buyer.constant)
theorem receipt {k : ℕ} (hit : covered k=true) : ∃ d,d<k ∧
    (∃ j,shortcutStep^[5] (gate k)=shortcutStep^[j] (gate d)) ∧
    (∃ j,shortcutStep^[13] (9*gate k-1)=shortcutStep^[j] (9*gate d-1)) :=by
  obtain ⟨s,mem,eq⟩:=List.any_eq_true.mp hit
  have addr : k%s.buyer.slope=s.buyer.constant :=by simpa using eq
  let t:=k/s.buyer.slope
  have e : value s.buyer t=k :=by unfold value t;rw [←addr,Nat.mod_add_div]
  obtain ⟨lt,low,high⟩:=contacts mem t
  rw [e] at lt low high
  exact ⟨_,lt,⟨_,low⟩,⟨_,high⟩⟩

private theorem walk {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) (x i : ℕ) :
    P x↔P (shortcutStep^[i] x) :=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

theorem pay {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) {k : ℕ} (hit : covered k=true)
    (below : ∀ d,d<k → (P (gate d)↔P (9*gate d-1))) : P (gate k)↔P (9*gate k-1) :=by
  obtain ⟨d,lt,⟨i,l⟩,⟨j,r⟩⟩:=receipt hit
  have left:=(walk inv (gate k) 5).trans (l ▸ (walk inv (gate d) i).symm)
  have right:=(walk inv (9*gate k-1) 13).trans (r ▸ (walk inv (9*gate d-1) j).symm)
  exact left.trans ((below d lt).trans right.symm)

theorem reduced {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) :
    (∀ n,0<n → (P n↔P 1)) ↔ ∀ k,Keep k → covered k=false → (P (gate k)↔P (9*gate k-1)) :=by
  constructor
  · intro all k keep _
    exact (OriginalSparseEvenCriterion.criterion inv).mp all k keep
  · intro yes
    apply (OriginalSparseEvenCriterion.criterion inv).mpr
    have all (k : ℕ) : P (gate k)↔P (9*gate k-1) :=by
      induction k using Nat.strong_induction_on with
      | ind k ih=>
        by_cases hit : covered k=true
        · exact pay inv hit ih
        by_cases keep : Keep k
        · exact yes k keep (Bool.eq_false_iff.mpr hit)
        · exact OriginalSparseEvenCriterion.smaller inv keep ih
    exact fun k _=>all k
#print axioms checked
#print axioms receipt
#print axioms reduced
end CollatzConjecture.OriginalSparseEvenDonors
