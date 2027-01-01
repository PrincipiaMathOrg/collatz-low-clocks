import Collatz.Community.Ledger.TriplingMersenneSupport

namespace CollatzConjecture.TriplingPositivePoleOriginalRequest
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def ray : RequestRay := ⟨561151,497664,1330138,1179648⟩
private def block : ℕ × ℕ × String := (64,872191,"kVG7kLwFNJrEncBuoJZl4kLwFNJr8wyqyccNOrB6JbtqMHXjzageyOrKzx14sGoncN3wnv3wyN857NMmKT4E6nPe1ImqeEuh_PO00gMaizDFhUvGBHLipy0Xso5YvGontHcsYRTlpvYMVm-ixUZ6LuCJCNJdBI1G_YdZdA9i4wIWEGTlBlyUZ")
private theorem actual_block : chunks[206]? = some block := rfl
private theorem actual_record : (readRows block.1 block.2.1 (unpack block.2.2))[17]? = some ray := by
  decide +kernel

/-- Literal membership in the unchanged, accepted 18,822-request table. -/
theorem row8677_request : ray ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨block,List.mem_of_getElem? actual_block,List.mem_of_getElem? actual_record⟩

/-- Every sufficiently high physical source has the original row's coordinates. -/
theorem original_coordinates {H k w : ℕ} (high : 23≤H)
    (shape : 17+243*k=2^H*w) :
    ∃ a, k=9237+8192*a ∧ 2^(H-2)*w-1=561151+497664*a := by
  have wp : 0<w := by
    by_contra h
    have : w=0 := by omega
    simp [this] at shape
  have power : 2^23≤2^H := Nat.pow_le_pow_right (by decide) high
  have scale : 2^H≤2^H*w := Nat.le_mul_of_pos_right _ wp
  have min : 9237≤k := by norm_num at power; omega
  have factor : 2^H=8192*2^(H-13) := by
    calc
      2^H=2^(13+(H-13)) := by congr 1; omega
      _=8192*2^(H-13) := by rw [pow_add]; norm_num
  have multiple : 17+243*k=8192*(2^(H-13)*w) := by
    rw [shape,factor]
    ring
  have residue : k%8192=1045 := by omega
  let a := (k-9237)/8192
  have base : k=9237+8192*a := by dsimp [a]; omega
  have four : 2^H=4*2^(H-2) := by
    calc
      2^H=2^(2+(H-2)) := by congr 1; omega
      _=4*2^(H-2) := by rw [pow_add]; norm_num
  refine ⟨a,base,?_⟩
  rw [base,four] at shape
  have scaled : 4*(2^(H-2)*w)=2244608+1990656*a := by nlinarith [shape]
  omega

private theorem no_drop (n f x : ℕ)
    (bound : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x=false := by
  induction f generalizing x with
  | zero =>
    have h : n ≤ x := by simpa using bound 0 (by omega)
    simp [drops,Nat.not_lt.mpr h]
  | succ f ih =>
    have h : n ≤ x := by simpa using bound 0 (by omega)
    have next : drops n f (shortcutStep x)=false := ih _ (by
      intro i hi
      simpa only [iterate_succ_apply] using bound (i+1) (by omega))
    simp [drops,Nat.not_lt.mpr h,next]

/-- The inclusive binary-horizon survival condition pays this actual request. -/
theorem original_support (t : ℕ)
    (survives : ∀ i ≤ (561151+497664*t).size,
      561151+497664*t ≤ shortcutStep^[i] (561151+497664*t)) :
    S (1330138+1179648*t) := by
  change sparse Nat.size paperRequests (parent ray t)=true
  apply sparse_of_request row8677_request (by decide)
  · change (1330138+1179648*t)%144=10
    omega
  · change drops (561151+497664*t) (561151+497664*t).size (561151+497664*t)=false
    exact no_drop _ _ _ survives

#print axioms row8677_request
#print axioms original_coordinates
#print axioms original_support
end CollatzConjecture.TriplingPositivePoleOriginalRequest
