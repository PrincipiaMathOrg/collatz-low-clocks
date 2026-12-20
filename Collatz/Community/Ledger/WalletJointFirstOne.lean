import Collatz.Community.Ledger.WalletJointTermination
namespace CollatzConjecture.WalletJointFirstOne
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible)
open WalletJointTermination (common cofinal)
local notation "T" =>shortcutStep
private theorem shrink (n j : ℕ) : n≤2^j*(T^[j] n) :=by
  induction j generalizing n with
  | zero=>simp
  | succ j ih=>
    have first : n≤2*T n :=by simp only [shortcutStep,Nat.even_iff];split <;> omega
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ (ih _))
private theorem initial (p : Arm) (u : ℕ) : u≤val p u :=by
  have hp : 0<p.slope:=Nat.pos_of_ne_zero (by rintro z;have h:=p.odd;rw [z] at h;exact Nat.not_odd_zero h)
  exact (Nat.le_mul_of_pos_left u hp).trans (Nat.le_add_left _ _)

/-- The common time can be taken to be the literal first hit for every arm.
Both the starting parameter and this first-hit time are unbounded inside
every prescribed dyadic cylinder. -/
theorem first (p : Arm) (e : ℕ) (primary : p.slope=3^e) (xs : List Arm)
    (comp : ∀ q∈xs,Compatible p q) (D R N : ℕ) :
    ∃ y>N,∃ j>N,∀ q∈p::xs,T^[j] (val q (R+2^D*y))=1 ∧
      ∀ i<j,T^[i] (val q (R+2^D*y))≠1 :=by
  classical
  obtain ⟨d,r,rb,joined⟩:=common p xs comp D R
  let K:=D+d
  let A:=R+2^D*r
  let cap:=N+2^(max K N)+1
  obtain ⟨n,ge,j0,hit,_⟩:=cofinal p e primary [] (by simp) K A cap
  let y:=r+2^d*n
  let u:=R+2^D*y
  have addr : A+2^K*n=u:=by dsimp [A,K,u,y];rw [pow_add];ring
  rw [addr] at hit
  have nle : n≤y:=by
    have h:=Nat.le_mul_of_pos_left n (by positivity : 0<2^d)
    dsimp [y];omega
  have yle : y≤u:=by
    have h:=Nat.le_mul_of_pos_left y (by positivity : 0<2^D)
    dsimp [u];omega
  have large (q : Arm) : 2^max K N<val q u:=by have vv:=initial q u;unfold cap at ge;omega
  have later (q : Arm) {i : ℕ} (at_one : T^[i] (val q u)=1) : i > (max K N) := by
    by_contra! le
    have bound:=shrink (val q u) i
    rw [at_one,Nat.mul_one] at bound
    exact (large q).not_ge (bound.trans (Nat.pow_le_pow_right (by decide) le))
  have existsHit : ∃ z : ℕ,T^[z] (val p u)=1:=⟨j0,hit⟩
  let j:=Nat.find existsHit
  have fj : T^[j] (val p u)=1:=Nat.find_spec existsHit
  have mn:=later p fj
  have equal {q : Arm} (mem : q∈p::xs) {i : ℕ} (lo : K ≤ i) : T^[i] (val p u)=T^[i] (val q u) :=by
    rcases List.mem_cons.mp mem with rfl|m
    · rfl
    have h : T^[K] (val p u)=T^[K] (val q u):=joined q m n
    rw [show i=i-K+K by omega,Function.iterate_add_apply,Function.iterate_add_apply (T) _ _ (val q u),h]
  have caplt : N < cap :=Nat.lt_succ_of_le (Nat.le_add_right N _)
  refine ⟨y,(caplt.trans_le ge).trans_le nle,j,(Nat.le_max_right K N).trans_lt mn,?_⟩
  intro q m
  refine ⟨(equal m (by omega : K ≤ j)).symm.trans fj,?_⟩
  intro i small hitq
  have late:=later q hitq
  exact Nat.find_min existsHit small ((equal m (by omega : K ≤ i)).trans hitq)

/-- Arbitrarily long blocks of consecutive positive integers have the very same
first hitting time of one, in any prescribed dyadic class of block starts. -/
theorem blocks (length D R N : ℕ) :
    ∃ y>N,∃ j>N,∀ a≤length,T^[j] (R+2^D*y+a)=1 ∧
      ∀ i<j,T^[i] (R+2^D*y+a)≠1 :=by
  let arm (a:ℕ) : Arm:=⟨a,1,by decide⟩
  let xs:=(List.range (length+1)).map arm
  have comp : ∀ q∈xs,Compatible (arm 0) q :=by
    intro q m;obtain ⟨a,_,rfl⟩:=List.mem_map.mp m;exact ⟨0,0,rfl⟩
  obtain ⟨y,yb,j,jb,all⟩:=first (arm 0) 0 rfl xs comp D R N
  refine ⟨y,yb,j,jb,?_⟩;intro a le
  have m : arm a∈xs:=List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩
  simpa only [arm,val,Nat.one_mul,Nat.add_comm a] using all (arm a) (List.mem_cons_of_mem _ m)
#print axioms first
#print axioms blocks
end CollatzConjecture.WalletJointFirstOne
