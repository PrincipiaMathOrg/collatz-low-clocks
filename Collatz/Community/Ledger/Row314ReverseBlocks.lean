import Collatz.Community.Ledger.Row314ReverseTernary

namespace CollatzConjecture.Row314ReverseBlocks
open Row314HeavyWords Row314ReverseTernary
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000

def Fits (C x B : ℕ) : Prop := ∃ y i, 0<y ∧ shortcutStep^[i] y=x ∧ C*y<B
def Both (C b B : ℕ) : Prop := Fits C b B ∧ Fits C (9*b-1) B

private theorem ceiling (fs : List Line) : ∃ K : ℕ, ∀ f∈fs, f.1+f.2 ≤ K := by
  induction fs with
  | nil => exact ⟨0,by simp⟩
  | cons f fs ih =>
    obtain ⟨K,h⟩:=ih
    refine ⟨K+(f.1+f.2),?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|mem
    · exact Nat.le_add_left .. 
    · exact (h g mem).trans (Nat.le_add_right ..)

theorem shared (fs : List Line) (C : ℕ) (ok : ∀ f∈fs, 0<f.2 ∧ ¬3 ∣ f.1) :
    ∃ m r : ℕ, 0<r ∧ ∀ z, ∀ f∈fs, let t:=r+3^m*z; Fits C (eval f t) t := by
  obtain ⟨K,h⟩:=ceiling fs
  obtain ⟨m,r,hits⟩:=common fs (K*C) ok
  refine ⟨m,r+3^m,by positivity,?_⟩
  intro z f hf
  let t := r+3^m+3^m*z
  have pos : 0<t := by unfold t;positivity
  have e : r+3^m*(z+1)=t := by unfold t;ring
  have hit := hits (z+1) f hf
  rw [e] at hit
  obtain ⟨y,i,yp,ye,fee⟩:=hit
  refine ⟨y,i,yp,ye,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=K)
  rw [←Nat.mul_assoc]
  apply fee.trans_le
  calc
    _ ≤ f.1*t+f.2*t := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _
    _ ≤ K*t := by rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (h f hf)

def other (f : Line) : Line := (9*f.1-1,9*f.2)

theorem menu (fs : List Line) (C : ℕ) (ok : ∀ f∈fs, 0<f.2 ∧ ¬3 ∣ f.1) :
    ∃ m r : ℕ, 0<r ∧ ∀ z, ∀ f∈fs, let t:=r+3^m*z; Both C (eval f t) t := by
  obtain ⟨m,r,rp,all⟩:=shared (fs ++ fs.map other) C (by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact ok f h
    obtain ⟨g,mem,rfl⟩:=List.mem_map.mp h
    have := ok g mem
    simp only [other];omega)
  refine ⟨m,r,rp,?_⟩
  intro z f hf
  refine ⟨all z f (List.mem_append_left _ hf),?_⟩
  have hit := all z (other f) (List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
  have same (v : ℕ) : eval (other f) v=9*eval f v-1 := by
    have := ok f hf
    simp only [eval,other,Nat.mul_add,Nat.mul_assoc];omega
  simpa only [same] using hit

theorem blocks (a s L C : ℕ) (sp : 0<s) :
    ∃ m r : ℕ, 0<r ∧ ∀ z j, j<L → let t:=r+3^m*z
      Both C (buyer (a+s*(t+j))) t := by
  let f := fun j => (buyer (a+s*j),576*s)
  obtain ⟨m,r,rp,all⟩:=menu ((List.range L).map f) C (by
    intro g hg
    obtain ⟨j,_,rfl⟩:= List.mem_map.mp hg
    simp only [f,buyer];omega)
  refine ⟨m,r,rp,?_⟩
  intro z j hj
  have h := all z (f j) (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
  have eq (t : ℕ) : eval (f j) t=buyer (a+s*(t+j)) := by unfold eval f buyer;ring
  simpa only [eq] using h

#print axioms shared
#print axioms menu
#print axioms blocks
end CollatzConjecture.Row314ReverseBlocks
