import Collatz.Ledger.HLImpulseDecode

/-!
# Finite-range solutions on an arbitrary series of affine blocks

Use the impulse 2^e-2 as forcing, so that an extra unit gap multiplies
the state without adding a translation.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two)
open HLScopeFilter HLPriority
open HLScopeRange (Bounded)
open HLScopeField (Light)

variable {V : ℕ → F} {z : F} {e x p c w : Seq} {i j n t : ℕ}

noncomputable def slope (z : F) (t : ℕ) := (2:F)^t/(2*z)

noncomputable def mass (z : F) (w : Seq) (i : ℕ) : ℕ → F
  | 0 => 0
  | t+1 => (2:F)^w i-2 + slope z (w i)*mass z w (i+1) t

noncomputable def scale (z : F) (w : Seq) (i : ℕ) : ℕ → F
  | 0 => 1
  | t+1 => slope z (w i)*scale z w (i+1) t

def Flow (z : F) (e : Seq) (V : ℕ → F) :=
  (Set.range V).Finite ∧ ∀ i, V i = (2:F)^e i-2+slope z (e i)*V (i+1)

theorem flow (nz : z ≠ 0) (h : Light (2*z) e) : ∃ V, Flow z e V := by
  obtain ⟨_,U,f,q⟩ := h
  refine ⟨fun i => (2*z-2)*U i-2*z,?_,fun i => ?_⟩
  · apply (f.image (fun a => (2*z-2)*a-2*z)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  dsimp only
  unfold slope
  field_simp
  linear_combination (z-1) * q i

theorem Flow.light (v : Flow z e V) (nz : z ≠ 0) (ne : z ≠ 1) (b : Bounded e) :
    Light (2*z) e := by
  have m : 2*z-2 ≠ 0 := fun p => ne (by linear_combination p/2)
  refine ⟨b,fun i => (V i+2*z)/(2*z-2),?_,fun i => ?_⟩
  · apply (v.1.image (fun a => (a+2*z)/(2*z-2))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  dsimp only
  rw [v.2 i]
  unfold slope
  field_simp
  ring

theorem Flow.core (v : Flow z e V) (h : Train w n e c p) (i j t : ℕ)
    (l : j+t ≤ n) :
    V (c i+j) = mass z w j t + scale z w j t * V (c i+(j+t)) := by
  induction t generalizing j with
  | zero => simp [mass,scale]
  | succ t ih =>
    rw [v.2 (c i+j),h.read i j (by omega),ite_eq_left (by omega),Nat.add_assoc,
      ih (j+1) (by omega),mass,scale,show j+1+t=j+(t+1) by omega]
    ring

theorem Flow.pause (v : Flow z e V) (h : Train w n e c p) (i j t : ℕ)
    (l : n ≤ j) (b : j+t ≤ n+p i) :
    V (c i+j) = (1/z)^t * V (c i+(j+t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih (by omega),v.2 (c i+(j+t)),h.read i (j+t) (by omega),
      ite_eq_right (by omega),slope,pow_one,sub_self,zero_add,pow_succ,mul_assoc,
      ←Nat.add_assoc j t 1,←Nat.add_assoc (c i) (j+t) 1]
    congr 2
    by_cases q : z=0
    · simp [q]
    field_simp

theorem Flow.block (v : Flow z e V) (h : Train w n e c p) (i : ℕ) :
    V (c i) = mass z w 0 n + (scale z w 0 n*(1/z)^p i)*V (c (i+1)) := by
  have q := v.core h i 0 n (by omega)
  rw [Nat.add_zero,Nat.zero_add,v.pause h i n (p i) le_rfl le_rfl,←h.len,←mul_assoc] at q
  exact q

theorem Train.heavy (h : Train w n e c p) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (nz : z ≠ 0) (s : ‖z‖<1) (ne : mass z w 0 n ≠ 0)
    (big : ∀ i, 1 < ‖scale z w 0 n*(1/z)^p i‖) :
    ¬ Light (2*z) e := by
  intro q
  obtain ⟨V,v⟩ := flow nz q
  have f : (Set.range (fun i => V (c i))).Finite := by
    apply v.1.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨c i,rfl⟩
  have sm : 1 < ‖1/z‖ := by rw [norm_div,norm_one]; exact one_lt_one_div (norm_pos_iff.mpr nz) s
  obtain ⟨i,j,l,a⟩ := pauses ne sm f big (v.block h)
  exact h.no_period hx u l a

#print axioms flow
#print axioms Flow.light
#print axioms Flow.core
#print axioms Flow.pause
#print axioms Flow.block
#print axioms Train.heavy

theorem Train.flow (h : Train w n e c p) (eq : mass z w 0 n = 0) :
    ∃ V, Flow z e V := by
  let g (j : ℕ) := mass z w j (n-j)
  have endg (j : ℕ) (l : n ≤ j) : g j=0 := by
    simp [g,Nat.sub_eq_zero_of_le l,mass]
  have fin : (Set.range g).Finite := by
    apply ((Set.finite_Iic n).image g).subset
    rintro _ ⟨j,rfl⟩
    rcases le_or_gt j n with l|l
    · exact ⟨j,l,rfl⟩
    exact ⟨n,Set.mem_Iic.mpr le_rfl,(endg _ le_rfl).trans (endg _ l.le).symm⟩
  obtain ⟨V,u⟩ := h.toLayout.spread g
  refine ⟨V,?_,fun t => ?_⟩
  · apply fin.subset
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,l,b⟩ := h.toLayout.locate t
    rw [h.len] at b
    exact ⟨t-c i,by rw [← u i _ (by omega),Nat.add_sub_of_le l]⟩
  obtain ⟨i,l,b⟩ := h.toLayout.locate t
  rw [h.len] at b
  obtain ⟨j,m,rfl⟩ : ∃ j, j < n+p i ∧ t=c i+j := ⟨t-c i,by omega,by omega⟩
  have edge : g 0=g (n+p i) := by
    rw [endg (n+p i) (by omega)]
    exact eq
  rw [u i j m,h.read i j m,Nat.add_assoc,h.extend u edge (j+1) (by omega)]
  split_ifs with q
  · unfold g
    rw [show n-j=(n-(j+1))+1 by omega,mass]
  rw [endg j (by omega),endg (j+1) (by omega)]
  ring

theorem Train.light (h : Train w n e c p) (eq : mass z w 0 n = 0)
    (nz : z ≠ 0) (s : ‖z‖<1) : Light (2*z) e := by
  obtain ⟨V,v⟩ := h.flow eq
  apply v.light nz (fun q => by rw [q,norm_one] at s; exact s.false)
  refine ⟨max 1 ((Finset.range n).sup w),fun i => ?_⟩
  rcases h.read_at i with q | ⟨j,l,q⟩
  · rw [q]
    exact le_max_left _ _
  rw [q]
  exact le_trans (Finset.le_sup (f:=w) (Finset.mem_range.mpr l)) (le_max_right _ _)

theorem Train.expand (h : Train w n e c p) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (nz : z ≠ 0) (s : ‖z‖<1) (ne : mass z w 0 n ≠ 0)
    (big : 1 < ‖scale z w 0 n‖) : ¬ Light (2*z) e := by
  apply h.heavy hx u nz s ne
  intro i
  rw [norm_mul,norm_pow]
  have sm : 1 < ‖1/z‖ := by rw [norm_div,norm_one]; exact one_lt_one_div (norm_pos_iff.mpr nz) s
  exact big.trans_le (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ sm.le))

#print axioms Train.flow
#print axioms Train.light
#print axioms Train.expand

end CollatzConjecture.HLImpulse
