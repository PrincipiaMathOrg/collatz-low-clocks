import Collatz.Community.Ledger.OriginalAffineMeetingRatio

/-! # One common ordinary state for a finite family of affine trajectories

Each pairwise contact survives subsequent binary refinements. A finite
set of starts whose slopes differ by powers of three can therefore be
synchronized at one clock on a single parameter progression.
-/
namespace CollatzConjecture.OriginalAffineCommonMeeting

open Function
open OriginalParallelRayMeeting (Sync)
local notation "T" => shortcutStep
set_option Elab.async false

structure Ray where
  base : ℕ
  exponent : ℕ

def Ray.val (p : Ray) (M t : ℕ) := p.base+(M*3^p.exponent)*t

theorem common (M : ℕ) (pos : 0<M) (hub : Ray) (rays : List Ray) :
    ∃ j c : ℕ,∀ t : ℕ,∀ p∈rays,
      T^[j] (p.val M (c+2^j*t))=T^[j] (hub.val M (c+2^j*t)) := by
  induction rays with
  | nil => exact ⟨0,0,by simp⟩
  | cons p ps ih =>
    obtain ⟨i,b,old⟩:=ih
    have pair : Sync p.base (M*3^p.exponent) hub.base (M*3^hub.exponent) :=
      OriginalAffineMeetingRatio.common p.base hub.base p.exponent hub.exponent M pos
    have inner:=(OriginalAffineMeetingRatio.inside
      (Nat.mul_pos pos (by positivity : 0<3^p.exponent))
      (Nat.mul_pos pos (by positivity : 0<3^hub.exponent)) b i).mpr pair
    obtain ⟨j,z,join⟩:=inner
    refine ⟨i+j,b+2^i*z,?_⟩
    intro t f hf
    let n:=z+2^j*t
    have address : b+2^i*z+2^(i+j)*t=b+2^i*n := by dsimp only [n];rw [pow_add];ring
    rw [address]
    rcases List.mem_cons.mp hf with rfl|tail
    · have entry (q : Ray) : q.val M (b+2^i*n)=q.base+(M*3^q.exponent)*b+((M*3^q.exponent)*2^i)*n := by
        dsimp only [Ray.val];ring
      have h:=join t
      change T^[j] (f.base+(M*3^f.exponent)*b+((M*3^f.exponent)*2^i)*n)=
        T^[j] (hub.base+(M*3^hub.exponent)*b+((M*3^hub.exponent)*2^i)*n) at h
      rw [entry,entry,iterate_add_apply T i j,iterate_add_apply T i j,h]
    · have h:=old n f tail
      rw [Nat.add_comm i j,iterate_add_apply T j i,iterate_add_apply T j i,h]

/-- The finite family may be synchronized inside every specified binary
class of its parameter. -/
theorem inside (M : ℕ) (pos : 0<M) (hub : Ray) (rays : List Ray) (a h : ℕ) :
    ∃ j c : ℕ,∀ t : ℕ,∀ p∈rays,
      T^[j] (p.val M (a+2^h*(c+2^j*t)))=T^[j] (hub.val M (a+2^h*(c+2^j*t))) := by
  let shift (p : Ray) : Ray := ⟨p.val M a,p.exponent⟩
  obtain ⟨j,c,hit⟩:=common (M*2^h) (Nat.mul_pos pos (by positivity)) (shift hub) (rays.map shift)
  refine ⟨j,c,?_⟩
  intro t p hp
  have action (x : Ray) (n : ℕ) : x.val M (a+2^h*n)=(shift x).val (M*2^h) n := by
    dsimp only [Ray.val,shift];ring
  rw [action,action]
  exact hit t (shift p) (List.mem_map.mpr ⟨p,hp,rfl⟩)

#print axioms common
#print axioms inside
end CollatzConjecture.OriginalAffineCommonMeeting
