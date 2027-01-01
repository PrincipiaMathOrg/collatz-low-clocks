import Collatz.Community.Ledger.SparseSuffixCap

namespace CollatzConjecture.SparseAddressBound
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open Finset SparseSuffixBound SparseSuffixCap
set_option maxHeartbeats 1050000
set_option maxRecDepth 16000

def Separate (x : ℕ → ℕ) (d : ℕ) (s : Finset ℕ) :=
  ∀ i∈s, ∀ j∈s, x i ≡ x j [MOD 3^d] → i=j

theorem fiber {x : ℕ → ℕ} {d : ℕ} (s : Finset ℕ) (sep : Separate x d s)
    {w : List Bool} (sm : odds w ≤ d) (hit : ∀ i∈s, Address w (x i)) :
    s.card ≤ 3^(d-odds w) := by
  let a:=3^(odds w)
  let b:=3^(d-odds w)
  have ap : 0<a := by unfold a;positivity
  have prod : 3^d=a*b := by unfold a b;rw [←pow_add,Nat.add_sub_of_le sm]
  let f (i : ℕ):=x i % 3^d / a
  change s.card ≤ b
  rw [←Finset.card_range b]
  apply Finset.card_le_card_of_injOn f
  · intro i _
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul ap,mul_comm,←prod]
    exact Nat.mod_lt _ (by positivity)
  intro i hi j hj eq
  have z : x i ≡ x j [MOD a] := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
    ((hit i hi).trans (hit j hj).symm)
  have div : a ∣ 3^d := pow_dvd_pow 3 sm
  have r : (x i % 3^d)%a=(x j % 3^d)%a := by
    rw [Nat.mod_mod_of_dvd _ div,Nat.mod_mod_of_dvd _ div];exact z
  apply sep i hi j hj
  change x i % 3^d = x j % 3^d
  have hi' := Nat.mod_add_div (x i%3^d) a
  have hj' := Nat.mod_add_div (x j%3^d) a
  unfold f at eq
  rw [r,eq] at hi'
  exact hi'.symm.trans hj'

theorem shorter (u v : List Bool) : odds v ≤ odds (u++v) := by
  induction u with
  | nil => exact le_rfl
  | cons b u ih => cases b <;> simp only [List.cons_append,odds] <;> omega

def Can (R d X : ℕ) := ∃ w, odds w≤d ∧ Good R w ∧ Address w X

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

theorem count {x : ℕ → ℕ} {R d : ℕ} (s : Finset ℕ) (sep : Separate x d s)
    (all : ∀ i∈s, Can R d (x i)) : R*s.card ≤ 3^d := by
  have b:=countWith s sep all 0 0 0 (fun _ _ w _ _ p =>
    ⟨p++w,[],0,0,by simp,le_rfl,rfl,Nat.ModEq.refl _⟩)
  simpa [cap] using b

theorem conditioned {x : ℕ → ℕ} {R d n h t : ℕ} (s : Finset ℕ) (sep : Separate x d s)
    (all : ∀ i∈s, Can R d (x i)) (big : ∀ w, Good R w → n ≤ w.length)
    (phase : ∀ i∈s, 0<x i ∧ x i ≡ t [MOD 3^h]) :
    2^n*(R*s.card) ≤ 3^d*cap n h t := by
  apply countWith s sep all n h t
  intro i hi w a addr p
  obtain ⟨y,_,hw⟩:=positive_source w (phase i hi).1 addr
  exact ⟨p,w,y,x i,rfl,big w a.1,hw,(phase i hi).2⟩

#print axioms countWith
#print axioms conditioned

#print axioms fiber
#print axioms count
end CollatzConjecture.SparseAddressBound
