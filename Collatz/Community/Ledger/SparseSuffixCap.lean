import Collatz.Community.Ledger.SparseSuffixBound

namespace CollatzConjecture.SparseSuffixCap
open TriplingPhysicalBitHorizonWords SparseSuffixBound TriplingInverseWordFirstAddress Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

def cap : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1
  | n+1,0,_ => 2^(n+1)
  | n+1,h+1,x => cap n (h+1) (2*x) + if 2*x%3=1 then cap n h (2*x/3) else 0

theorem value : cap 21 4 89 = 38119 := by decide +kernel

def Compatible (n h x : ℕ) (z : List Bool) :=
  ∃ p w y X, z=p++w ∧ n≤w.length ∧ Route w y X ∧ X ≡ x [MOD 3^h]

noncomputable def admissible (L n h x : ℕ) :=
  open Classical in (bits L).filter (Compatible n h x)

theorem snoc (u : List Bool) (b : Bool) (y X : ℕ) (hw : Route (u++[b]) y X) :
    ∃ r : ℕ, Route u y r ∧ Route [b] r X := by
  induction u generalizing y with
  | nil => exact ⟨y,rfl,hw⟩
  | cons a u ih =>
    cases a with
    | false =>
      obtain ⟨v,eq,go⟩:=hw
      obtain ⟨r,hr,t⟩:=ih v go
      exact ⟨r,⟨v,eq,hr⟩,t⟩
    | true =>
      obtain ⟨v,eq,go⟩:=hw
      obtain ⟨r,hr,t⟩:=ih v go
      exact ⟨r,⟨v,eq,hr⟩,t⟩

theorem branch {L n h x : ℕ} :
    admissible (L+1) (n+1) (h+1) x ⊆
      (admissible L n (h+1) (2*x)).image (· ++ [false]) ∪
      (if 2*x%3=1 then (admissible L n h (2*x/3)).image (· ++ [true]) else ∅) := by
  classical
  intro z hz
  obtain ⟨bl,p,w,y,X,eq,len,route,hx⟩:=mem_filter.mp hz
  induction w using List.reverseRecOn with
  | nil => simp at len
  | append_singleton u b _ =>
    rw [←List.append_assoc] at eq
    rw [bits_iff,eq,List.length_append,List.length_singleton] at bl
    rw [List.length_append,List.length_singleton] at len
    have len' : p++u ∈ bits L := (bits_iff ..).mpr (by omega)
    obtain ⟨r,hr,last⟩:=snoc u b y X route
    have rel:=hx.mul_left 2
    cases b with
    | false =>
      obtain ⟨v,rv,vx⟩:=last
      change v=X at vx
      rw [←vx,←rv] at rel
      exact mem_union_left _ (mem_image.mpr ⟨p++u,mem_filter.mpr
        ⟨len',p,u,y,r,rfl,by omega,hr,rel⟩,eq.symm⟩)
    | true =>
      obtain ⟨v,rv,vx⟩:=last
      change v=X at vx
      rw [←vx,←rv] at rel
      have dig := rel.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero h))
      have hx' : 2*x%3=1 := by change (3*r+1)%3=2*x%3 at dig;omega
      have eq' : 2*x=3*(2*x/3)+1 := by omega
      rw [eq',pow_succ'] at rel
      have nxt := Nat.ModEq.mul_left_cancel' (by decide : 3≠0)
        (Nat.ModEq.add_right_cancel' 1 rel)
      rw [ite_eq_left hx']
      exact mem_union_right _ (mem_image.mpr ⟨p++u,mem_filter.mpr
        ⟨len',p,u,y,r,rfl,by omega,hr,nxt⟩,eq.symm⟩)

theorem limit {L n : ℕ} (nl : n≤L) (h x : ℕ) :
    (admissible L n h x).card ≤ cap n h x*2^(L-n) := by
  classical
  induction n generalizing L h x with
  | zero =>
    rw [cap,one_mul,Nat.sub_zero,←bits_size]
    exact card_filter_le .. 
  | succ n ih =>
    cases h with
    | zero =>
      rw [cap,←pow_add,Nat.add_sub_of_le nl,←bits_size]
      exact card_filter_le ..
    | succ h =>
      cases L with
      | zero => omega
      | succ L =>
        rw [cap,add_mul,Nat.succ_sub_succ_eq_sub]
        apply (card_le_card branch).trans
        apply (card_union_le _ _).trans
        apply Nat.add_le_add (card_image_le.trans (ih (by omega) _ _))
        split
        · exact card_image_le.trans (ih (by omega) _ _)
        · simp

#print axioms branch
#print axioms limit
#print axioms value
end CollatzConjecture.SparseSuffixCap
