import Collatz.Community.Ledger.AffineRankAdaptive
import Collatz.Community.Ledger.AffineSurvivorCount
/-!
# Full normalization counts inside one directed indicator

For a fixed dyadic pair with distinct normalizations, a binary prefix gives
an adjacent pair on a ternary progression. Project the differences of
later columns to the consecutive edges of the depth-k normalization list.
Keeping the first arrival of each new vertex after the initial one gives
exactly layerSize k minus one independent differences.

For (8n+5, 8n+6), the two residues 10753 and 10754 modulo 32768 give
opposite orientations of one adjacent pair. The same bound follows for
the one-sided indicator, allowing arbitrary coefficient fields and errors
on a small set of rows. An upper bound is still required.
-/

namespace CollatzConjecture.AR
open Finset

section First
variable {β : Type} [DecidableEq β]

/-- Indices at which a new value is seen, excluding the initial index. -/
def firstEdges (z : ℕ → β) (m : ℕ) : Finset ℕ :=
  (range m).filter (fun i => 0 < i ∧ z i ∉ (range i).image z)

theorem mem_firstEdges (z : ℕ → β) (m i : ℕ) :
    i ∈ firstEdges z m ↔ 0 < i ∧ i < m ∧ (∀ j < i, z j ≠ z i) := by
  rw [firstEdges,mem_filter,mem_range]
  constructor
  · rintro ⟨lt,pos,h⟩
    exact ⟨pos,lt,fun j hj e => h (mem_image.mpr ⟨j,mem_range.mpr hj,e⟩)⟩
  · rintro ⟨pos,lt,h⟩
    refine ⟨lt,pos,?_⟩
    intro hit
    obtain ⟨j,hj,e⟩ := mem_image.mp hit
    exact h j (mem_range.mp hj) e

theorem card_firstEdges (z : ℕ → β) {m : ℕ} (hm : 0 < m) :
    (firstEdges z m).card + 1 = ((range m).image z).card := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases pos : 0 < m
    · have prev := ih pos
      have fresh : m ∉ firstEdges z m := by simp [mem_firstEdges]
      rw [firstEdges,range_add_one,filter_insert,image_insert]
      by_cases seen : z m ∈ (range m).image z
      · simp only [pos,seen,not_true_eq_false,and_false,ite_false,insert_eq_of_mem seen]
        exact prev
      · simp only [pos,seen,not_false_eq_true,and_self,ite_true]
        unfold firstEdges at fresh prev
        rw [card_insert_of_notMem fresh, card_insert_of_notMem seen, prev]
    · have hm0 : m = 0 := by omega
      simp [hm0, firstEdges]
end First

/-- Triangular differences induce a nontrivial coefficient vector on their endpoints. -/
theorem edge_coeffs {K : Type} [Field K] (S : Finset ℕ) (p q : ℕ → F)
    (h : ∀ i ∈ S, ∀ j ∈ S, j ≤ i → p i ≠ q j ∧ (p i = p j → i = j))
    (a : ↥S → K) (ha : ∃ i, a i ≠ 0) :
    ∃ b : ↥(S.image p ∪ S.image q) → K, (∃ i, b i ≠ 0) ∧
      ∀ f : F → K, ∑ i : ↥S, a i * (f (p i) - f (q i)) =
        ∑ j : ↥(S.image p ∪ S.image q), b j * f j := by
  classical
  let E := S.image p ∪ S.image q
  let P : ↥S → ↥E := fun i => ⟨p i, mem_union_left _ (mem_image_of_mem p i.property)⟩
  let Q : ↥S → ↥E := fun i => ⟨q i, mem_union_right _ (mem_image_of_mem q i.property)⟩
  let δ (u v : ↥E) : K := if u = v then 1 else 0
  let b (u : ↥E) := ∑ i : ↥S, a i * (δ u (P i) - δ u (Q i))
  refine ⟨b, ?_, ?_⟩
  · let supp := univ.filter (fun i : ↥S => a i ≠ 0)
    have ne : supp.Nonempty := by
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let i := supp.max' ne
    have hi : a i ≠ 0 := (mem_filter.mp (supp.max'_mem ne)).2
    have distinct : P i ≠ Q i := fun e => (h i i.property i i.property le_rfl).1 (congrArg Subtype.val e)
    refine ⟨P i, ?_⟩
    dsimp only [b]
    rw [sum_eq_single i]
    · simpa [δ,distinct] using hi
    · intro j _ hj
      by_cases hj0 : a j = 0
      · simp [hj0]
      have le : j ≤ i := supp.le_max' j (mem_filter.mpr ⟨mem_univ _, hj0⟩)
      obtain ⟨hq,hp⟩ := h i i.property j j.property le
      have nq : P i ≠ Q j := fun e => hq (congrArg Subtype.val e)
      have np : P i ≠ P j := fun e => hj (Subtype.ext (hp (congrArg Subtype.val e)).symm)
      simp [δ,nq,np]
    · simp
  · intro f
    have eval (v : ↥E) : ∑ u : ↥E, δ u v * f u = f v := by simp [δ,ite_mul]
    dsimp only [b]
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [mul_assoc,sub_mul,←mul_sum,sum_sub_distrib]
    exact congrArg (fun y => a i * y) (congrArg₂ (· - ·) (eval (P i)).symm (eval (Q i)).symm)

#print axioms mem_firstEdges
#print axioms card_firstEdges
#print axioms edge_coeffs
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open PairWindow
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem col_nat (d r : ℕ) : col d r = ⟨O d r, (T^[d] r : ℤ)⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [col,ih,shortcutOddCount_succ_last, Function.iterate_succ_apply']
    simp only [F.step,F.odd,F.raw,Bool.false_eq_true,ite_false,mul_zero,zero_add]
    rcases Nat.mod_two_eq_zero_or_one (T^[d] r) with h | h
    · have hh : (T^[d] r : ℤ) % 2 ≠ 1 := by omega
      rw [h, Nat.add_zero,shortcutStep_of_mod_two_eq_zero h]
      simp [hh]
    · have hh : (T^[d] r : ℤ) % 2 = 1 := by omega
      rw [h,shortcutStep_of_mod_two_eq_one h]
      simp [hh]

private theorem odd_adjacent :
    SChart id upper (fun z => z+1) id 1 1 := by
  refine ⟨1,1,fun n => ?_⟩
  simp only [Function.iterate_one, id_eq, pow_one, upper]
  rw [shortcutStep_of_mod_two_eq_one (by omega : (1+2*n)%2 = 1),
      shortcutStep_of_mod_two_eq_zero (by omega : (3*(1+2*n)-1)%2 = 0)]
  omega

private theorem restrict_col (d L a r n : ℕ) :
    T^[d+L] (2^d*(a+2^L*n)+r) =
      T^[d+L] (2^d*a+r)+3^O (d+L) (2^d*a+r)*n := by
  rw [show 2^d*(a+2^L*n)+r = 2^d*a+r+2^(d+L)*n by rw [pow_add];ring,
      shortcutIterate_add_two_pow_mul]

private theorem restrict_job (d L r n : ℕ) :
    T^[d+L] (2^d*n+r) = T^[L] (arm (T^[d] r,O d r) n) := by
  rw [Nat.add_comm d L, Function.iterate_add_apply, Nat.add_comm _ r,
      shortcutIterate_add_two_pow_mul]
  rfl

/-- If the two columns are distinct, a single binary prefix makes their
iterates an adjacent pair. The prefix lies in its canonical binary range. -/
theorem adjacent_chart (d r s : ℕ) (ne : col d r ≠ col d s) :
    ∃ L e a b : ℕ, a < 2^L ∧ ∀ n : ℕ,
      T^[d+L] (2^d*(a+2^L*n)+r) = (b+3^e*n)+1 ∧
      T^[d+L] (2^d*(a+2^L*n)+s) = b+3^e*n := by
  let j : Job := ((T^[d] r,O d r),(T^[d] s,O d s))
  have diff : j.1 ≠ j.2 := by
    intro h
    have xy : T^[d] r = T^[d] s := congrArg Prod.fst h
    have eq : O d r = O d s := congrArg Prod.snd h
    exact ne (by rw [col_nat,col_nat,xy,eq])
  obtain ⟨k,x,y,t,_,chart⟩ := chart_back diff
  have enter : SChart (arm j.1) (arm j.2) id upper k t := ⟨x,y,chart⟩
  obtain ⟨u,_,hit⟩ := enter.trans odd_adjacent
  let L := k+1
  let a := u % 2^L
  let q := u / 2^L
  have tail (n : ℕ) :
      T^[d+L] (2^d*(a+2^L*(q+n))+r) = T^[d+L] (2^d*(a+2^L*(q+n))+s)+1 := by
    have split : a+2^L*(q+n) = u+2^L*n := by
      rw [Nat.mul_add,← Nat.add_assoc,show a+2^L*q=u from Nat.mod_add_div u (2^L)]
    rw [split,restrict_job,restrict_job]
    exact (hit n).1.trans (congrArg (· + 1) (hit n).2.symm)
  have zero := tail 0
  have one := tail 1
  rw [Nat.add_zero,restrict_col,restrict_col] at zero
  rw [restrict_col,restrict_col,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one] at one
  have slope : 3^O (d+L) (2^d*a+r) = 3^O (d+L) (2^d*a+s) := by omega
  rw [slope] at zero
  refine ⟨L,O (d+L) (2^d*a+s),a,T^[d+L] (2^d*a+s),Nat.mod_lt _ (Nat.two_pow_pos _),fun n => ?_⟩
  rw [restrict_col,restrict_col,slope]
  exact ⟨by omega,rfl⟩

#print axioms col_nat
#print axioms adjacent_chart
end CollatzConjecture.AR

/-!
# Transferring a whole normalization layer to a single adjacent pair
-/
namespace CollatzConjecture.AR
open Finset
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

def layerSize (k : ℕ) : ℕ := ((range (2^k)).image fun i : ℕ => col k i).card
def newEdges (k : ℕ) := firstEdges (fun i => col k i) (2^k)

theorem card_newEdges (k : ℕ) : (newEdges k).card + 1 = layerSize k :=
  card_firstEdges (fun i : ℕ => col k i) (Nat.two_pow_pos k)

private def endpoint (k e i q : ℕ) : F :=
  ⟨e+O k i,((T^[k] i + 3^O k i*q : ℕ) : ℤ)⟩

private def project (e : ℕ) (p : F) : F :=
  ⟨p.a-e, ((p.b.toNat % 3^(p.a-e) : ℕ) : ℤ)⟩

private theorem recover {k i : ℕ} (hi : i < 2^k) (e q : ℕ) :
    project e (endpoint k e i q) = col k i := by
  simp only [project,endpoint,Nat.add_sub_cancel_left,Int.toNat_natCast,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (LayerCount.cap k i hi),col_nat]

private theorem end_eval (k e i q n : ℕ) :
    T^[k] (i+2^k*(q+3^e*n)) = argument (endpoint k e i q) n := by
  have h : (3:ℤ)^(e+O k i)*(n:ℤ) + ((T^[k] i + 3^O k i*q : ℕ) : ℤ) =
      ((T^[k] i+3^O k i*(q+3^e*n):ℕ):ℤ) := by
    push_cast
    rw [pow_add]
    ring
  rw [shortcutIterate_add_two_pow_mul,argument]
  simp only [endpoint,h,Int.toNat_natCast]

theorem edge_window {d r s L e a b : ℕ} (ha : a < 2^L)
    (chart : ∀ n : ℕ, T^[d+L] (2^d*(a+2^L*n)+r) = (b+3^e*n)+1 ∧
      T^[d+L] (2^d*(a+2^L*n)+s) = b+3^e*n) (k : ℕ) :
    ∃ (u : ℕ → ℕ) (p q : ℕ → F),
      (∀ i ∈ newEdges k, u i < 2^(L+k)) ∧
      (∀ i ∈ newEdges k, ∃ w : ℕ, u i = a+2^L*w) ∧
      (∀ i ∈ newEdges k, ∀ j ∈ newEdges k, j ≤ i → p i ≠ q j ∧ (p i = p j → i = j)) ∧
      ∀ i ∈ newEdges k, ∀ n : ℕ,
        T^[d+L+k] (2^d*(2^(L+k)*n+u i)+r) = argument (p i) n ∧
        T^[d+L+k] (2^d*(2^(L+k)*n+u i)+s) = argument (q i) n := by
  have pick (i : ℕ) : ∃ w z : ℕ, w < 2^k ∧
      (i < 2^k → b + 3^e*w = i-1 + 2^k*z) := by
    by_cases lt : i < 2^k
    · obtain ⟨w,z,small,eq⟩ := PairedLayer.translate k e b (i-1) (by omega)
      exact ⟨w,z,small,fun _ => eq⟩
    exact ⟨0,0,Nat.two_pow_pos k,fun h => (lt h).elim⟩
  choose w z hw eq using pick
  refine ⟨fun i => a+2^L*w i,fun i => endpoint k e i (z i),
    fun i => endpoint k e (i-1) (z i),?_,fun i _ => ⟨w i,rfl⟩,?_,?_⟩
  · intro i _
    calc
      a+2^L*w i < 2^L+2^L*w i := Nat.add_lt_add_right ha _
      _ = 2^L*(w i+1) := by ring
      _ ≤ 2^L*2^k := Nat.mul_le_mul_left _ (hw i)
      _ = _ := (pow_add _ _ _).symm
  · intro i hi j hj le
    obtain ⟨_,ti,new⟩ := (mem_firstEdges _ _ _).mp hi
    obtain ⟨sj,tj,_⟩ := (mem_firstEdges _ _ _).mp hj
    constructor
    · intro h
      have h' := congrArg (project e) h
      rw [recover ti,recover (show j-1 < 2^k by omega)] at h'
      exact new (j-1) (by omega) h'.symm
    · intro h
      have h' := congrArg (project e) h
      rw [recover ti,recover tj] at h'
      by_contra ne
      exact new j (by omega) h'.symm
  · intro i hi n
    obtain ⟨si,ti,_⟩ := (mem_firstEdges _ _ _).mp hi
    have v : b+3^e*(w i+2^k*n) = (i-1)+2^k*(z i+3^e*n) := by
      rw [Nat.mul_add,←Nat.add_assoc,eq i ti]
      ring
    have u : b+3^e*(w i+2^k*n)+1 = i+2^k*(z i+3^e*n) := by rw [v];omega
    dsimp only
    rw [show 2^(L+k)*n+(a+2^L*w i) = a+2^L*(w i+2^k*n) by rw [pow_add];ring,
      Nat.add_comm (d+L) k,Function.iterate_add_apply shortcutStep k (d+L),Function.iterate_add_apply shortcutStep k (d+L),
      (chart _).1,(chart _).2,u,v,end_eval,end_eval]
    exact ⟨rfl,rfl⟩

#print axioms card_newEdges
#print axioms edge_window
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Finset Filter
open scoped Classical

/-- The signed difference of the two labels at a common parameter. -/
def dif (K : Type*) [Field K] (f : ℕ → Bool) (d r s n : ℕ) : K :=
  (if f (2^d*n+r) then 1 else 0) - (if f (2^d*n+s) then 1 else 0)

def EdgeTests (f : ℕ → Bool) (d r s D k : ℕ) (u : ℕ → ℕ) (B j : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (a : ↥(newEdges k) → K) (c : K), (∃ i, a i ≠ 0) →
    2^j < j^B * ((Ico (2^j) (2*2^j)).filter fun n =>
      c + ∑ i, a i * dif K f d r s (2^D*n+u i) ≠ 0).card

theorem test_chart {d r s L e a b : ℕ} (ha : a < 2^L)
    (chart : ∀ n : ℕ, shortcutStep^[d+L] (2^d*(a+2^L*n)+r) = (b+3^e*n)+1 ∧
      shortcutStep^[d+L] (2^d*(a+2^L*n)+s) = b+3^e*n) (k : ℕ) :
    ∃ u : ℕ → ℕ, (∀ i ∈ newEdges k, u i < 2^(L+k)) ∧
      (∀ i ∈ newEdges k, ∃ w : ℕ, u i = a+2^L*w) ∧
      ∀ f : ℕ → Bool, (∀ n, 0 < n → f n = f (shortcutStep n)) → Separates f →
        ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, EdgeTests f d r s (L+k) k u B j := by
  obtain ⟨u,p,q,small,form,tri,hit⟩ := edge_window ha chart k
  refine ⟨u,small,form,?_⟩
  intro f stable sep
  let E := (newEdges k).image p ∪ (newEdges k).image q
  obtain ⟨B,freq⟩ := simultaneous (fun i : ↥E => i.val)
    (fun n i => f (argument i.val n)) EventuallyEq.rfl stable sep Subtype.val_injective
  refine ⟨B,freq.mono ?_⟩
  intro j hj K _ coeff c nz
  obtain ⟨v,nv,expansion⟩ := edge_coeffs (newEdges k) p q tri coeff nz
  have hi := hj K v c nv
  apply lt_of_lt_of_le hi
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨mem,ne⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem,?_⟩
  let label (z : F) : K := if f (argument z n) then 1 else 0
  have row (i : ↥(newEdges k)) :
      dif K f d r s (2^(L+k)*n+u i) = label (p i) - label (q i) := by
    have pn : 0 < n := (Nat.two_pow_pos j).trans_le (mem_Ico.mp mem).1
    unfold dif label
    rw [iterate_label stable (d+L+k) (2^d*(2^(L+k)*n+u i)+r) (by positivity),
      iterate_label stable (d+L+k) (2^d*(2^(L+k)*n+u i)+s) (by positivity),
      (hit i i.property n).1, (hit i i.property n).2]
  simp only [row,expansion label]
  exact ne

/-- All weights, fields and constants are tested on common high-index octaves.
The number of selected differences is exactly layerSize k minus one. -/
theorem pair_rank (d r s : ℕ) (ne : col d r ≠ col d s) :
    ∃ L : ℕ, ∀ k : ℕ, ∃ u : ℕ → ℕ, (∀ i ∈ newEdges k, u i < 2^(L+k)) ∧
      ∀ f : ℕ → Bool, (∀ n, 0 < n → f n = f (shortcutStep n)) → Separates f →
        ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, EdgeTests f d r s (L+k) k u B j := by
  obtain ⟨L,_,_,_,ha,chart⟩ := adjacent_chart d r s ne
  refine ⟨L,fun k => ?_⟩
  obtain ⟨u,sm,_,t⟩ := test_chart ha chart k
  exact ⟨u,sm,t⟩

theorem five_cut :
    ∀ k : ℕ, ∃ u : ℕ → ℕ, (∀ i ∈ newEdges k, u i < 2^(5+k)) ∧
      ∀ f : ℕ → Bool, (∀ n, 0 < n → f n = f (shortcutStep n)) → Separates f →
        ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, EdgeTests f 3 5 6 (5+k) k u B j := by
  intro k
  suffices chart : ∀ n : ℕ,
      shortcutStep^[3+5] (2^3*(18+2^5*n)+5) = (16+3^3*n)+1 ∧
      shortcutStep^[3+5] (2^3*(18+2^5*n)+6) = 16+3^3*n by
    obtain ⟨u,sm,_,t⟩ := test_chart (by decide) chart k
    exact ⟨u,sm,t⟩
  intro n
  have small : shortcutStep^[8] 149 = 17 ∧ shortcutStep^[8] 150 = 16 ∧
      shortcutOddCount 8 149 = 3 ∧ shortcutOddCount 8 150 = 3 := by decide +kernel
  rw [show 2^3*(18+2^5*n)+5 = 149+2^8*n by ring,
      show 2^3*(18+2^5*n)+6 = 150+2^8*n by ring,
      shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,
      small.1,small.2.1,small.2.2.1,small.2.2.2]
  constructor <;> omega

#print axioms test_chart
#print axioms pair_rank
#print axioms five_cut
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter Finset
open scoped Classical

/-- Indicator of the requested orientation in the fixed small pair. -/
def directed (K : Type) [Field K] (f : ℕ → Bool) (x : ℕ) : K :=
  if f (8*x+5) = true ∧ f (8*x+6) = false then 1 else 0

private theorem exchange (n : ℕ) :
    shortcutStep^[18] (8*(10754+2^15*n)+5) = (718+3^7*n)+1 ∧
    shortcutStep^[18] (8*(10754+2^15*n)+6) = 718+3^7*n ∧
    shortcutStep^[18] (8*(10753+2^15*n)+5) = 718+3^7*n ∧
    shortcutStep^[18] (8*(10753+2^15*n)+6) = (718+3^7*n)+1 := by
  have t : shortcutStep^[18] 86037 = 719 ∧ shortcutStep^[18] 86038 = 718 ∧
      shortcutStep^[18] 86029 = 718 ∧ shortcutStep^[18] 86030 = 719 ∧
      shortcutOddCount 18 86037 = 7 ∧ shortcutOddCount 18 86038 = 7 ∧
      shortcutOddCount 18 86029 = 7 ∧ shortcutOddCount 18 86030 = 7 := by decide +kernel
  obtain ⟨e,f,g,h,i,j,k,l⟩ := t
  rw [show 8*(10754+2^15*n)+5=86037+2^18*n by ring,
      show 8*(10754+2^15*n)+6=86038+2^18*n by ring,
      show 8*(10753+2^15*n)+5=86029+2^18*n by ring,
      show 8*(10753+2^15*n)+6=86030+2^18*n by ring]
  simp only [shortcutIterate_add_two_pow_mul,e,f,g,h,i,j,k,l,true_and,and_self]
  ring

theorem directed_diff {f : ℕ → Bool} (stable : ∀ n, 0 < n → f n = f (shortcutStep n))
    (K : Type) [Field K] (n : ℕ) :
    directed K f (10754+2^15*n) - directed K f (10753+2^15*n) =
      dif K f 3 5 6 (10754+2^15*n) := by
  have step (m : ℕ) :
      f (8*m+5) = f (shortcutStep^[18] (8*m+5)) ∧
      f (8*m+6) = f (shortcutStep^[18] (8*m+6)) :=
    ⟨iterate_label stable 18 _ (by positivity),iterate_label stable 18 _ (by positivity)⟩
  obtain ⟨a,b,c,d⟩ := exchange n
  unfold directed dif
  simp only [show (2:ℕ)^3=8 by decide,(step _).1,(step _).2,a,b,c,d]
  cases hu : f (718+3^7*n+1) <;> cases hv : f (718+3^7*n) <;> simp

/-- At each fixed binary cut, test selected differences of the directed-bit
columns. All columns in both terms use offsets strictly below the cut. -/
def DirectedTests (f : ℕ → Bool) (k : ℕ) (u : ℕ → ℕ) (B j : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (a : ↥(newEdges k) → K) (c : K), (∃ i, a i ≠ 0) →
    2^j < j^B * ((Ico (2^j) (2*2^j)).filter fun n =>
      c + ∑ i, a i * (directed K f (2^(15+k)*n+u i) -
        directed K f (2^(15+k)*n+(u i-1))) ≠ 0).card

theorem oriented_rank (k : ℕ) :
    ∃ u : ℕ → ℕ, (∀ i ∈ newEdges k, 0 < u i ∧ u i < 2^(15+k)) ∧
      ∀ f : ℕ → Bool, (∀ n, 0 < n → f n = f (shortcutStep n)) → Separates f →
        ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, DirectedTests f k u B j := by
  have chart (n : ℕ) :
      shortcutStep^[3+15] (2^3*(10754+2^15*n)+5) = (718+3^7*n)+1 ∧
      shortcutStep^[3+15] (2^3*(10754+2^15*n)+6) = 718+3^7*n :=
    ⟨(exchange n).1,(exchange n).2.1⟩
  obtain ⟨u,small,form,tests⟩ := test_chart (by decide) chart k
  refine ⟨u,fun i hi => ⟨?_,small i hi⟩,?_⟩
  · obtain ⟨w,e⟩ := form i hi
    rw [e]
    omega
  intro f stable sep
  obtain ⟨B,freq⟩ := tests f stable sep
  refine ⟨B,freq.mono ?_⟩
  intro j hj K _ coeff c nz
  have row (i : ↥(newEdges k)) (n : ℕ) :
      directed K f (2^(15+k)*n+u i) - directed K f (2^(15+k)*n+(u i-1)) =
      dif K f 3 5 6 (2^(15+k)*n+u i) := by
    obtain ⟨w,e⟩ := form i i.property
    rw [e,show 10754+2^15*w-1=10753+2^15*w by omega,
      show 2^(15+k)*n+(10754+2^15*w)=10754+2^15*(w+2^k*n) by rw [pow_add];ring,
      show 2^(15+k)*n+(10753+2^15*w)=10753+2^15*(w+2^k*n) by rw [pow_add];ring]
    exact directed_diff stable K _
  simp only [row]
  exact hj K coeff c nz

#print axioms directed_diff
#print axioms oriented_rank
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Finset Filter AffineCriterion
open scoped Classical

/-- A rank deficit on the directed indicator at one fixed cut suffices for
both open steps. The relation may change with the octave and the field. -/
theorem open_steps_of_directed_defect
    (k : ℕ)
    (drop : ∀ u : ℕ → ℕ, (∀ i ∈ newEdges k, 0 < u i ∧ u i < 2^(15+k)) →
      ∀ B : ℕ, ∀ᶠ j : ℕ in atTop, ∃ (K : Type) (_ : Field K)
        (a : ↥(newEdges k) → K) (c : K), (∃ i, a i ≠ 0) ∧
        j^B * ((Ico (2^j) (2*2^j)).filter fun n =>
          c + ∑ i, a i * (directed K reachesOneBool (2^(15+k)*n+u i) -
            directed K reachesOneBool (2^(15+k)*n+(u i-1))) ≠ 0).card ≤ 2^j) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  by_contra fail
  obtain ⟨u,small,all⟩ := oriented_rank k
  obtain ⟨B,freq⟩ := all reachesOneBool inv (separates_of_failure fail)
  obtain ⟨j,high,K,field,a,c,nz,low⟩ := (freq.and_eventually (drop u small B)).exists
  exact (high K a c nz).not_ge low

#print axioms open_steps_of_directed_defect
end CollatzConjecture.AR
