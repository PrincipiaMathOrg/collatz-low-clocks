import Collatz.Community.Ledger.WalletPrunedForest
import Collatz.Community.Ledger.WalletSlopeComponent

namespace CollatzConjecture.WalletPrimitiveSlope
open WalletCutBuyer (Edges step)
open WalletPersistentCut (All Joined)
open RayComponentCore (link)
open NativeUpperPathAPI (Form)
open AffineMergeChecker (Aff)
open WalletGermContacts (Route)

/-- Exact factor of a native affine slope remaining after removal of all twos
and threes. Its value at zero is zero. -/
def primitive (s : ℕ) : ℕ := ordCompl[3] (ordCompl[2] s)

theorem mul (a b : ℕ) : primitive (a*b)=primitive a*primitive b :=by
  unfold primitive;rw [Nat.ordCompl_mul,Nat.ordCompl_mul]
theorem two (s : ℕ) : primitive (2*s)=primitive s :=by
  rw [mul,show primitive 2=1 by decide +kernel,one_mul]
theorem three (s : ℕ) : primitive (3*s)=primitive s :=by
  rw [mul,show primitive 3=1 by decide +kernel,one_mul]

theorem restore (s : ℕ) :
    ∃ a b : ℕ,s=2^a*3^b*primitive s :=by
  let q:=ordCompl[2] s
  refine ⟨s.factorization 2,q.factorization 3,?_⟩
  have x:2^(s.factorization 2)*q=s:=Nat.ordProj_mul_ordCompl_eq_self s 2
  have y:3^(q.factorization 3)*primitive s=q:=Nat.ordProj_mul_ordCompl_eq_self q 3
  rw [Nat.mul_assoc,y,x]

private theorem powers {K : ℕ→Prop} {p : ℕ} (move : ∀ n,K (p*n) ↔ K n) (a t : ℕ) :
    K (p^a*t) ↔ K t :=by
  induction a with
  | zero=>simp
  | succ a ih=>rw [pow_succ',Nat.mul_assoc,move,ih]

/-- The primitive slope class captures *all* invariants of doubling and
tripling. In particular the exact graph filter has a computable predicate. -/
theorem complete (s t : ℕ) : primitive s=primitive t ↔
    ∀ K : ℕ→Prop,(∀ n,K (2*n) ↔ K n)→(∀ n,K (3*n) ↔ K n)→(K s ↔ K t) :=by
  constructor
  · intro eq K dbl tri
    have collapse (n : ℕ) : K n ↔ K (primitive n) :=by
      obtain ⟨a,b,r⟩:=restore n
      calc K n ↔ K (2^a*(3^b*primitive n)) :=by rw [←Nat.mul_assoc,←r]
           _ ↔ K (primitive n) :=(powers dbl _ _).trans (powers tri _ _)
    exact (collapse s).trans ((Iff.of_eq (congrArg K eq)).trans (collapse t).symm)
  · intro every
    exact (every (fun n=>primitive s=primitive n) (by intro n;rw [two]) (by intro n;rw [three])).mp rfl

theorem smooth (s : ℕ) : primitive s=1 ↔ ∃ a b : ℕ,s=2^a*3^b :=by
  constructor
  · intro h;obtain ⟨a,b,r⟩:=restore s
    exact ⟨a,b,by simpa only [h,mul_one] using r⟩
  · rintro ⟨a,b,rfl⟩
    have K (p : ℕ) (move : ∀ n,primitive (p*n)=primitive n) (i n : ℕ) :
        primitive (p^i*n)=primitive n :=by
      induction i with
      | zero=>simp
      | succ i ih=>rw [pow_succ',Nat.mul_assoc,move,ih]
    rw [K _ two]
    simpa only [mul_one] using (K _ three b 1).trans (show primitive 1=1 by decide +kernel)

theorem forest (b : Form) (H : List Form) (n : ℕ) :
    All step (Joined (Edges (H.map link)) id (link b).1 (link b).2) n id ↔
    All step (Joined (Edges ((H.filter (fun f=>decide (primitive f.s=primitive b.s))).map link))
      id (link b).1 (link b).2) n id :=
  WalletPrunedForest.original (K:=fun s=>primitive s=primitive b.s)
    (fun s=>by rw [two]) (fun s=>by rw [three]) b H n rfl

theorem germ {H : List Aff} {z : ℕ} {f g : Aff} (h : Route H z f g) :
    Route (H.filter (fun a=>decide (primitive a.s=primitive f.s))) z f g :=
  WalletSlopeComponent.restrict (K:=fun s=>primitive s=primitive f.s)
    (fun s=>by rw [two]) (fun s=>by rw [three]) h rfl
#print axioms restore
#print axioms complete
#print axioms smooth
#print axioms forest
#print axioms germ
end CollatzConjecture.WalletPrimitiveSlope
