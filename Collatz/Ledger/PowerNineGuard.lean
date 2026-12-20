import Collatz.Ledger.PowerPairTrace

/-!
# Avoid both deep first-step valuations

Each call supplies its own congruence witness. Cutting the exponent
at the call clock suffices to make the entire affine family stay
outside both high classes.
-/
namespace CollatzConjecture.PowerNineGuard
open PowerPairTransfer
open PowerPairTrace (Uses)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 96000
set_option maxHeartbeats 77000000
set_option exponentiation.threshold 8192

def Low (k t : ℕ) := ¬2^k ∣ 1487+2187*t ∧ ¬2^k ∣ 13379+19683*t

instance lowDec (k t : ℕ) : Decidable (Low k t) := by unfold Low;infer_instance

def outside (k : ℕ) (c : Call) : Bool :=
  let h:=min k c.clock
  decide (2^h ∣ c.index.slope ∧ Low h c.index.constant)

def avoid (k : ℕ) : Tree → Bool
  | .leaf _ cs => cs.all (outside k)
  | .node a b c => avoid k a && avoid k b && avoid k c

def certify (k : ℕ) (S : Plan) (f : Form) (t : Tree) : Bool :=
  check S f t && avoid k t

variable {k h m a b v t : ℕ} {c : Call} {f : Form} {x y z : Tree} {S : Plan}

theorem stays (le : h≤k) (p : 2^h ∣ b) (u : ¬2^h ∣ a) :
    ¬2^k ∣ a+b := by
  intro q
  exact u ((Nat.dvd_add_iff_left p).mpr ((pow_dvd_pow 2 le).trans q))

theorem guarded (p : outside k c=true) (n : ℕ) : Low k (value c.index n) := by
  unfold outside at p
  have q : 2^min k c.clock ∣ c.index.slope ∧ Low (min k c.clock) c.index.constant :=
    of_decide_eq_true p
  change Low k (c.index.constant+c.index.slope*n)
  unfold Low
  rw [Nat.mul_add,Nat.mul_add 19683,←Nat.add_assoc,←Nat.add_assoc]
  have e:=dvd_mul_of_dvd_left q.1 n
  exact ⟨stays (min_le_left ..) (dvd_mul_of_dvd_right e _) q.2.1,
    stays (min_le_left ..) (dvd_mul_of_dvd_right e _) q.2.2⟩

theorem branch (a : certify k S (child f 0) x=true) (b : certify k S (child f 1) y=true)
    (d : certify k S (child f 2) z=true) : certify k S f (.node x y z)=true := by
  simp only [certify,check,avoid,Bool.and_eq_true_iff] at *
  exact ⟨⟨⟨a.1,b.1⟩,d.1⟩,⟨⟨a.2,b.2⟩,d.2⟩⟩

theorem restrict (a : avoid k x=true) (p : Uses f v t x) : Low k t := by
  induction x generalizing f with
  | leaf j cs =>
    obtain ⟨i,_,c,m,rfl⟩:=p
    rw [avoid,List.all_eq_true] at a
    exact guarded (a c m) i
  | node l r s il ir is' =>
    simp only [avoid,Bool.and_eq_true_iff] at a
    rw [Uses] at p
    rcases p with p|p|p
    · exact il a.1.1 p
    · exact ir a.1.2 p
    exact is' a.2 p

theorem failure {P : ℕ → Prop} (inv : Inv P) (a : certify k S f x=true) (n : ℕ)
    (m : ¬Test S.source P (value f n)) :
    ∃ d, Uses f (value f n) d x ∧ 0<d ∧ d<value S.bound (value f n) ∧
      Low k d ∧ ¬Test S.target P d := by
  obtain ⟨yes,safe⟩:=Bool.and_eq_true_iff.mp a
  obtain ⟨d,u,p,b,miss⟩:=PowerPairTrace.failure inv yes n m
  exact ⟨d,u,p,b,restrict safe u,miss⟩

#print axioms stays
#print axioms guarded
#print axioms branch
#print axioms restrict
#print axioms failure
end CollatzConjecture.PowerNineGuard
