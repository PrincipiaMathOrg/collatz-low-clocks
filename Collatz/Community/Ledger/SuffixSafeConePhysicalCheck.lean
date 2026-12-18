import Collatz.Community.Ledger.RegistryHistogramComposition

/-! Each affected price residue stores a short list of rejected quotients.
A physical row checks just the finite residue cycle of its own stride, and
tests the literal published survival predicate at each listed quotient. -/
namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalCheck
open TriplingOneFamilySparseRequests

def hasQ (query : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | f+1,z => if z=0 then false else decide (z%512-1=query) || hasQ query f (z/512)

def everyQ (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | f+1,z => if z=0 then true else test (z%512-1) && everyQ test f (z/512)

private theorem listed {query : ℕ} {test : ℕ → Bool} (f z : ℕ)
    (ck : everyQ test f z=true) (mem : hasQ query f z=true) : test query=true := by
  induction f generalizing z with
  | zero => simp [hasQ] at mem
  | succ f ih =>
    by_cases zero : z=0
    · simp [hasQ,zero] at mem
    rw [everyQ,if_neg zero] at ck
    rw [hasQ,if_neg zero] at mem
    have both:=Bool.and_eq_true_iff.mp ck
    rcases Bool.or_eq_true_iff.mp mem with h|h
    · simpa only [of_decide_eq_true h] using both.1
    · exact ih _ both.2 h

def tableCheck (m base stride : ℕ) (test : ℕ → Bool) :=
  let p:=m/(m.gcd stride)
  decide (0<p ∧ (stride*p)%m=0) && (List.range p).all fun t => test ((base+stride*t)%m)

private theorem table_sound {m b d : ℕ} {test : ℕ → Bool} (how : tableCheck m b d test=true) (t : ℕ) :
    test ((b+d*t)%m)=true := by
  let p:=m/(m.gcd d)
  have h:=(Bool.and_eq_true_iff.mp how)
  have good : 0<p ∧ (d*p)%m=0 := of_decide_eq_true h.1
  have small:=List.all_eq_true.mp h.2 (t%p) (List.mem_range.mpr (Nat.mod_lt _ good.1))
  obtain ⟨w,hw⟩:=Nat.dvd_of_mod_eq_zero good.2
  have split : d*t=d*(t%p)+(d*p)*(t/p) := by
    calc d*t=d*(t%p + p*(t/p)) := by rw [Nat.mod_add_div]
         _ = _ := by ring
  have sum : b+d*t=b+d*(t%p)+m*(w*(t/p)) := by rw [split,hw];ring
  rw [sum,Nat.add_mul_mod_self_left]
  exact small

def groupCheck (m : ℕ) (bit : ℕ → Bool) (bad : ℕ → ℕ) (r : RequestRay) :=
  tableCheck m (r.parentBase/144) (r.parentStride/144) fun a =>
    bit a && everyQ (fun q => !liveRay Nat.size r (10+144*(a+m*q))) 35 (bad a)

def passes (m : ℕ) (bit : ℕ → Bool) (bad : ℕ → ℕ) (k : ℕ) :=
  bit (k%m) && !hasQ (k/m) 35 (bad (k%m))

theorem group_sound {m : ℕ} {bit : ℕ → Bool} {bad : ℕ → ℕ} {r : RequestRay}
    (stride : r.parentStride%144=0) (ck : groupCheck m bit bad r=true) (t : ℕ)
    (phase : parent r t%144=10) (live : liveRay Nat.size r (parent r t)=true) :
    passes m bit bad (parent r t/144)=true := by
  have eq : r.parentStride=144*(r.parentStride/144) := by omega
  have mul : r.parentStride*t=144*((r.parentStride/144)*t) := by
    calc r.parentStride*t=(144*(r.parentStride/144))*t := congrArg (·*t) eq
         _ = _ := by ring
  have norm : parent r t/144=r.parentBase/144+(r.parentStride/144)*t := by
    unfold parent
    rw [mul]
    omega
  have comp:=table_sound ck t
  rw [←norm] at comp
  have both:=Bool.and_eq_true_iff.mp comp
  apply Bool.and_eq_true_iff.mpr
  refine ⟨both.1,?_⟩
  cases h : hasQ (parent r t/144/m) 35 (bad (parent r t/144%m)) with
  | false => rfl
  | true =>
    have no:=listed _ _ both.2 h
    have val : 10+144*((parent r t/144)%m+m*((parent r t/144)/m))=parent r t := by
      rw [Nat.mod_add_div]
      omega
    simp only [val,live,Bool.not_true,Bool.false_eq_true] at no

end CollatzConjecture.SuffixSafeWallet.ConePhysicalCheck
