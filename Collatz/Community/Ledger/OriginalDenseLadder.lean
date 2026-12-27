import Collatz.Community.Ledger.ThreeRowDenseMergers
namespace CollatzConjecture.OriginalDenseLadder
open Function
open private affine_hit from Collatz.Community.Ledger.DenseAffineMerger
open private unit_iterate ordered_merger from Collatz.Community.Ledger.ThreeRowDenseMergers
def arm (i v : ℕ):=3^i*v-1
def ray (d r n : ℕ):=2^d*n+r
private theorem refine_ray (d r e c n : ℕ) : ray d r (ray e c n)=ray (d+e) (ray d r c) n :=by
  unfold ray;rw [pow_add];ring

/-- A prescribed pair of ladder entries can be merged inside every dyadic parameter class. -/
theorem pair (d r i j : ℕ) : ∃ e c t,∀ n,
    shortcutStep^[t] (arm i (ray d r (ray e c n)))=shortcutStep^[t] (arm j (ray d r (ray e c n))) :=by
  obtain ⟨u,w,up,eq⟩:=affine_hit (2^d) r 3 0 (Nat.two_pow_pos _) (by decide)
    (show Nat.Coprime 3 (2^d) from (by decide : Nat.Coprime 3 2).pow_right _)
  let v:=ray d r u
  have vp : 0<v :=(Nat.mul_pos (Nat.two_pow_pos _) up).trans_le (Nat.le_add_right _ _)
  have mod : v%3=0 :=by dsimp [v,ray];omega
  let A (i : ℕ):=shortcutStep^[d] (arm i v)
  let J (i : ℕ):=shortcutOddCount d (arm i v)+i
  have good (i : ℕ) : ¬3∣A i :=by
    apply unit_iterate
    have div : 3∣3^i*v :=dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero mod) _
    have pos : 0<3^i*v :=Nat.mul_pos (Nat.pow_pos (by decide)) vp
    unfold arm;omega
  have value (i x : ℕ) : shortcutStep^[d] (arm i (ray d v x))=3^(J i)*1*x+A i :=by
    have pos : 0<3^i*v :=Nat.mul_pos (Nat.pow_pos (by decide)) vp
    have split : arm i (ray d v x)=arm i v+2^d*(3^i*x) :=by
      unfold arm ray;rw [Nat.mul_add,show 3^i*(2^d*x)=2^d*(3^i*x) by ring];omega
    rw [split,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
    unfold J A;rw [pow_add];ring
  have meet : ∃ e c t,∀ n,shortcutStep^[t] (3^(J i)*1*(ray e c n)+A i)=
      shortcutStep^[t] (3^(J j)*1*(ray e c n)+A j) :=by
    rcases le_total (J i) (J j) with le|le
    · exact ordered_merger 1 (A i) (A j) _ _ (by decide) le (good j)
    · obtain ⟨e,c,t,hh⟩:=ordered_merger 1 (A j) (A i) _ _ (by decide) le (good i)
      exact ⟨e,c,t,fun n=>(hh n).symm⟩
  obtain ⟨e,c,t,hh⟩:=meet
  refine ⟨e,c+u,t+d,fun n=>?_⟩
  have same : ray d r (ray e (c+u) n)=ray d v (ray e c n) :=by
    unfold v ray;ring
  rw [same]
  calc
    _ = shortcutStep^[t] (3^(J i)*1*(ray e c n)+A i) :=by rw [iterate_add_apply,value]
    _ = shortcutStep^[t] (3^(J j)*1*(ray e c n)+A j) :=hh n
    _ = _ :=by rw [iterate_add_apply,value]

/-- A simultaneous ordinary merger for every ladder arm through a prescribed finite height,
inside any given dyadic class of cofactors. -/
theorem dense (N d r : ℕ) : ∃ e c t,∀ n i,i≤N →
    shortcutStep^[t] (arm i (ray d r (ray e c n)))=shortcutStep^[t] (arm 0 (ray d r (ray e c n))) :=by
  induction N generalizing d r with
  | zero=>
    refine ⟨0,0,0,?_⟩
    intro n i h
    obtain rfl : i=0:=by omega
    rfl
  | succ N ih=>
    obtain ⟨e,c,t,hh⟩:=ih d r
    obtain ⟨f,b,s,new⟩:=pair (d+e) (ray d r c) (N+1) 0
    refine ⟨e+f,ray e c b,s+t,fun n i hi=>?_⟩
    have old := hh (ray f b n)
    have eq : ray (e+f) (ray e c b) n=ray e c (ray f b n) :=(refine_ray e c f b n).symm
    rw [eq]
    by_cases h : i≤N
    · have a:=old i h
      conv_lhs=>rw [iterate_add_apply,a]
      conv_rhs=>rw [iterate_add_apply]
    · obtain rfl : i=N+1:=by omega
      have a:=new n
      rw [←refine_ray] at a
      rw [Nat.add_comm s t]
      conv_lhs=>rw [iterate_add_apply,a]
      conv_rhs=>rw [iterate_add_apply]
#print axioms pair
#print axioms dense
end CollatzConjecture.OriginalDenseLadder
