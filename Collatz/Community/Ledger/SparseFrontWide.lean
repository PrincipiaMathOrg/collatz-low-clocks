import Collatz.Community.Ledger.SparseFrontTower

namespace CollatzConjecture.SparseFrontWide
open TriplingPhysicalBitHorizonWords SparseSuffixBound TriplingInverseWordFirstAddress Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

open SparseSuffixCap (cap)
theorem snoc_odds (u : List Bool) (a : Bool) :
    odds (u++[a]) = odds u + if a then 1 else 0 := by
  induction u with
  | nil => cases a <;> rfl
  | cons b u ih => cases b <;> simp only [List.cons_append,odds,ih];omega

def Compatible (n h x : ℕ) (z : List Bool) :=
  ∃ p w y X, z=p++w ∧ (n≤w.length ∨ h≤odds w) ∧ Route w y X ∧ X ≡ x [MOD 3^h]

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
  | nil => simp [odds] at len
  | append_singleton u b _ =>
    rw [←List.append_assoc] at eq
    rw [bits_iff,eq,List.length_append,List.length_singleton] at bl
    rw [List.length_append,List.length_singleton,snoc_odds] at len
    have len' : p++u ∈ bits L := (bits_iff ..).mpr (by omega)
    obtain ⟨r,hr,last⟩:=snoc u b y X route
    have rel:=hx.mul_left 2
    cases b with
    | false =>
      obtain ⟨v,rv,vx⟩:=last
      change v=X at vx
      rw [←vx,←rv] at rel
      exact mem_union_left _ (mem_image.mpr ⟨p++u,mem_filter.mpr
        ⟨len',p,u,y,r,rfl,by simp at len;omega,hr,rel⟩,eq.symm⟩)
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
        ⟨len',p,u,y,r,rfl,by simp at len;omega,hr,nxt⟩,eq.symm⟩)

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

open SparseAddressBound (Separate Can fiber shorter)
theorem countWith {x : ℕ → ℕ} {R d : ℕ} (s : Finset ℕ) (sep : Separate x d s)
    (all : ∀ i∈s, Can R d (x i)) (n h t : ℕ)
    (cover : ∀ i∈s, ∀ w, First R w → Address w (x i) → ∀ p : List Bool,
      Compatible n h t (p++w)) :
    2^n*(R*s.card) ≤ 3^d*cap n h t := by
  classical
  have choose1 : ∀ i, ∃ w, i∈s → First R w ∧ odds w≤d ∧ Address w (x i) := by
    intro i
    by_cases h : i∈s
    · obtain ⟨w,l,g,a⟩:=all i h
      obtain ⟨u,v,e,p⟩:=first_suffix R w g
      rw [e] at l a
      exact ⟨v,fun _ => ⟨p,(shorter u v).trans l,substring_address u v a⟩⟩
    exact ⟨[],fun hi => (h hi).elim⟩
  choose f hf using choose1
  let words:=s.image f
  let L:=max n (words.sup List.length)
  have nl : n≤L := le_max_left ..
  have len : ∀ w∈words,List.length w ≤ L := fun _ h => (Finset.le_sup h).trans (le_max_right ..)
  have ok : ∀ w∈words,First R w ∧ odds w≤d := by
    intro w hw
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hw
    exact ⟨(hf i hi).1,(hf i hi).2.1⟩
  have dis : (↑words : Set (List Bool)).PairwiseDisjoint (cyl L) :=
    fun u hu v hv ne => disjoint_words (ok u hu).1 (ok v hv).1 ne L
  have inc : words.biUnion (cyl L) ⊆ admissible L n h t := by
    intro z hz
    obtain ⟨w,hw,zw⟩:=mem_biUnion.mp hz
    obtain ⟨v,vh,rfl⟩:=mem_image.mp zw
    apply mem_filter.mpr
    constructor
    · rw [bits_iff,List.length_append,(bits_iff _ _).mp vh,Nat.sub_add_cancel (len w hw)]
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hw
    exact cover i hi _ (hf i hi).1 (hf i hi).2.2 v
  have kt:=(card_le_card inc).trans (limit nl h t)
  rw [card_biUnion dis] at kt
  simp only [cyl_size] at kt
  let part (w : List Bool):=s.filter (fun i => f i=w)
  have sum : ∑ w∈words,(part w).card=s.card := by
    have eq:=sum_fiberwise_of_maps_to (s:=s) (t:=words) (g:=f)
      (fun i hi => mem_image_of_mem f hi) (fun _ => (1:ℕ))
    simpa [part] using eq
  have single : ∀ w∈words,(2^L*R)*(part w).card ≤ 3^d*2^(L-w.length) := by
    intro w hw
    have l := (ok w hw).2
    have sub : part w ⊆ s := Finset.filter_subset _ _
    have c : (part w).card ≤ 3^(d-odds w) := by
      apply fiber (x:=x) _ (fun i hi j hj => sep i (sub hi) j (sub hj)) l
      intro i hi
      obtain ⟨is,eq⟩:=mem_filter.mp hi
      rw [←eq];exact (hf i is).2.2
    have g : R*2^w.length ≤ 3^(odds w):=(ok w hw).1.1
    calc
      _ = (R*2^w.length)*(part w).card*2^(L-w.length) := by
        conv => lhs;rw [←Nat.add_sub_of_le (len w hw),pow_add]
        ring
      _ ≤ 3^(odds w)*3^(d-odds w)*2^(L-w.length) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul g c)
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le l]
  have h:=Finset.sum_le_sum single
  rw [←Finset.mul_sum,←Finset.mul_sum,sum] at h
  have b:=h.trans (Nat.mul_le_mul_left _ kt)
  have lhs : (2^L*R)*s.card=2^n*(R*s.card)*2^(L-n) := by
    conv => lhs;rw [←Nat.add_sub_of_le nl,pow_add]
    ring
  rw [lhs,←mul_assoc (3^d)] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

theorem conditioned {x : ℕ → ℕ} {R d h t : ℕ} (s : Finset ℕ) (n : ℕ) (sep : Separate x d s)
    (all : ∀ i∈s, Can R d (x i)) (big : ∀ w, Good R w → h ≤ odds w)
    (phase : ∀ i∈s, 0<x i ∧ x i ≡ t [MOD 3^h]) :
    2^n*(R*s.card) ≤ 3^d*cap n h t := by
  apply countWith s sep all n h t
  intro i hi w a addr p
  obtain ⟨y,_,hw⟩:=positive_source w (phase i hi).1 addr
  exact ⟨p,w,y,x i,rfl,Or.inr (big w a.1),hw,(phase i hi).2⟩


#print axioms branch
#print axioms limit
#print axioms countWith
#print axioms conditioned
end CollatzConjecture.SparseFrontWide
