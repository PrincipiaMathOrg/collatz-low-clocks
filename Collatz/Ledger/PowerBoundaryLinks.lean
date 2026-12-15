import Collatz.Ledger.PowerBoundaryPaths

/-!
# Count losses through multiple directed comparisons

For each lost implication in the second family, a bounded list
contains all source indices which can charge that loss. Surviving
paths may share a target, so counting paths alone would not suffice.
-/
namespace CollatzConjecture.PowerBoundaryLinks
open PowerPairTransfer (Inv Plan Tree)
open PowerPairMultiplicity (readers slots)
open PowerBoundaryPaths (valid Skip lost)
open ThreeHeightSixGateCertificates (value)
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
set_option exponentiation.threshold 8192

variable {P A B D : ℕ → Prop} {C C' : ℕ → ℕ} {k l h a m e : ℕ}
  {S : Plan} {t : Tree}

def Link (A B : ℕ → Prop) (C : ℕ → ℕ) (k : ℕ) :=
  ∃ look : ℕ → List ℕ, (∀ y, (look y).length=k) ∧
    ∀ x, A x → ∃ y, x∈look y ∧ 0<y ∧ y<C x ∧ B y

def Loss (m : ℕ) (P : ℕ → Prop) (u : ℕ) :=
  0<u ∧ ¬(P (1+m*u) → P (2+m*u))

theorem flat (w : ℕ → List ℕ) (s : ∀ y, (w y).length=k) (u : List ℕ) :
    (u.flatMap w).length=u.length*k := by
  induction u with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,s,ih,List.length_cons,Nat.succ_mul]
    omega

theorem count (link : Link A B C k) (u v : Finset ℕ)
    (a : ∀ x∈u, A x) (b : ∀ x∈u, ∀ y, 0<y → y<C x → B y → y∈v) :
    u.card ≤ v.card*k := by
  obtain ⟨w,c,f⟩:=link
  let entries:=v.toList.flatMap w
  have sub : u ⊆ entries.toFinset := by
    intro x h
    obtain ⟨y,i,p,r,l⟩:=f x (a x h)
    exact List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨y,Finset.mem_toList.mpr (b x h y p r l),i⟩)
  have e : entries.length=v.card*k := by
    unfold entries
    rw [flat w c,Finset.length_toList]
  have small : entries.toFinset.card ≤ entries.length := List.toFinset_card_le entries
  exact (Finset.card_le_card sub).trans (small.trans_eq e)

theorem join (first : Link A B C k) (second : Link B D (fun y => h*y) l) :
    Link A D (fun i => h*C i) (l*k) := by
  obtain ⟨w,c,f⟩:=first
  obtain ⟨v,d,g⟩:=second
  refine ⟨fun z => (v z).flatMap w,fun z => ?_,?_⟩
  · rw [flat w c,d]
  intro x hx
  obtain ⟨y,r,_,b,p⟩:=f x hx
  obtain ⟨z,s,q,i,m⟩:=g y p
  exact ⟨z,List.mem_flatMap.mpr ⟨y,s,r⟩,q,i.trans_le (Nat.mul_le_mul_left _ b.le),m⟩

theorem weaken (link : Link A B C k) (price : ∀ i, C i ≤ C' i) :
    Link A B C' k := by
  obtain ⟨w,c,f⟩:=link
  refine ⟨w,c,fun x hx => ?_⟩
  obtain ⟨y,i,p,r,m⟩:=f x hx
  exact ⟨y,i,p,r.trans_le (price x),m⟩

def move (m a e : ℕ) : Plan :=
  ⟨⟨⟨1+m,m⟩,⟨2+m,m⟩⟩,⟨⟨1,a⟩,⟨2,a⟩⟩,⟨2^e*(1+m),2^e*m⟩⟩

theorem shift (inv : Inv P) (mp : 0 < m) (ap : 0 < a)
    (ok : valid 1 [] (move m a e) ⟨0,1⟩ t=true) (sz : slots t=k) :
    Link (Loss m P) (Loss a P) (fun x => 2^e*(m+1)*x) k := by
  refine ⟨fun y => (readers ⟨0,1⟩ y t).map Nat.succ,fun y => ?_,?_⟩
  · rw [List.length_map,PowerPairMultiplicity.count,sz]
  rintro (_|j) ⟨p,q⟩
  · omega
  have fail : lost (move m a e).source P j := by
    change ¬(P (1+m+m*j) → P (2+m+m*j))
    rw [show 1+m+m*j=1+m*(j+1) by ring, show 2+m+m*j=2+m*(j+1) by ring]
    exact q
  have keep : ¬Skip 1 [] j := by simp [Skip]
  obtain ⟨y,r,w,b,z⟩:=PowerBoundaryPaths.root (S:=move m a e) mp ap inv ok keep fail
  refine ⟨y,List.mem_map.mpr ⟨j,r,rfl⟩,w,?_,w,z⟩
  change y<2^e*(1+m)+2^e*m*j at b
  apply b.trans_le
  calc
    _ = 2^e*(m+1)+2^e*m*j := by rw [Nat.add_comm 1 m]
    _ ≤ 2^e*(m+1)+2^e*(m+1)*j :=
      Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right j (Nat.mul_le_mul_left (2^e) (Nat.le_succ m)))
    _ = _ := by ring

#print axioms flat
#print axioms count
#print axioms join
#print axioms weaken
#print axioms shift
end CollatzConjecture.PowerBoundaryLinks
