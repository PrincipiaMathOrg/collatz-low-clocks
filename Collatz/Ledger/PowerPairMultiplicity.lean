import Collatz.Ledger.PowerPairDirected

/-!
# Counting distinct failures of an affine implication

A directed walk propagates a failed implication to a positive target
index. All source indices using a given target occur on a fixed list,
whose length is the number of call slots in the tree. The slope test
comes from the matched endpoints, even though the budget itself
allows a zero slope.
-/
namespace CollatzConjecture.PowerPairMultiplicity
open PowerPairTransfer
open PowerPairTrace (Uses)
open PowerPairDirected (Run path pass verify)
open ThreeHeightSixGateCertificates (Form value endpoint)
set_option maxHeartbeats 48000000
set_option maxRecDepth 55000

variable {x y f b : Form} {d n k : ℕ} {A : Pair} {c : Call}
  {cs : List Call} {S : Plan} {t : Tree} {P : ℕ → Prop}

theorem factor (i z : ℕ) : 0 < shortcutSlope i z := by
  induction i generalizing z with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [shortcutSlope]
    exact Nat.mul_pos (by split <;> decide) (ih _)

theorem positive (a : 0 < b.slope) (s : 0 < f.slope) (h : 2^k ∣ f.slope) :
    0 < (atEnd b f k).slope := by
  have q : 2^k ≤ f.slope := Nat.le_of_dvd s h
  have w : 1 ≤ b.slope := a
  have z := q.trans (show f.slope ≤ b.slope*f.slope from Nat.le_mul_of_pos_left _ w)
  exact Nat.mul_pos (factor ..) (Nat.div_pos z (Nat.two_pow_pos _))

theorem slope (right : 0<A.right.slope) (p : 0<x.slope)
    (ok : path A b x cs y=true) (mem : c∈cs) : 0<c.index.slope := by
  induction cs generalizing x with
  | nil => simp at mem
  | cons u us ih =>
    rw [path] at ok
    obtain ⟨l,q⟩:=Bool.and_eq_true_iff.mp ok
    have eq : x=atEnd A.left u.index u.clock :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp l).2
    have pay : fits b u := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
    have a : 0<u.index.slope := by
      by_contra! bad
      have z : u.index.slope=0 := by omega
      rw [eq] at p
      simp [atEnd,endpoint,substitute,z] at p
    rcases List.mem_cons.mp mem with rfl|m
    · exact a
    exact ih (positive right a pay.2.2.2) q m

def recover (f : Form) (d : ℕ) (c : Call) :=
  value f ((d-c.index.constant)/c.index.slope)

theorem exact_index (p : 0<c.index.slope) :
    recover f (value c.index n) c=value f n := by
  unfold recover
  rw [show value c.index n-c.index.constant=c.index.slope*n by unfold value;omega,
    Nat.mul_div_cancel_left _ p]

def slots : Tree → ℕ
  | .leaf _ cs => cs.length
  | .node a b c => slots a+slots b+slots c

def readers (f : Form) (d : ℕ) : Tree → List ℕ
  | .leaf _ cs => cs.map (recover f d)
  | .node a b c =>
    readers (child f 0) d a ++ readers (child f 1) d b ++ readers (child f 2) d c

theorem count (t : Tree) (f : Form) (d : ℕ) :
    (readers f d t).length=slots t := by
  induction t generalizing f with
  | leaf => simp [readers,slots]
  | node a b c i j k => simp only [readers,slots,List.length_append,i,j,k]

theorem used (left : 0<S.source.left.slope) (right : 0<S.target.right.slope)
    (p : 0<f.slope) (ok : verify S f t=true) (h : Uses f n d t) :
    n ∈ readers f d t := by
  induction t generalizing f with
  | leaf k cs =>
    obtain ⟨i,rfl,c,m,rfl⟩:=h
    rw [verify] at ok
    unfold PowerPairDirected.pass at ok
    rw [Bool.and_eq_true_iff] at ok
    have pos:=positive left p (k:=k) (of_decide_eq_true ok.1)
    rw [readers]
    exact List.mem_map.mpr ⟨c,m,exact_index (slope right pos ok.2 m)⟩
  | node a b c i j k =>
    simp only [verify,Bool.and_eq_true_iff] at ok
    have q (u : ℕ) : 0 < (child f u).slope := Nat.mul_pos (by decide : 0<3) p
    simp only [readers,List.mem_append,or_assoc]
    rw [Uses] at h
    rcases h with l|l|l
    · exact .inl (i (q 0) ok.1.1 l)
    · exact .inr (.inl (j (q 1) ok.1.2 l))
    · exact .inr (.inr (k (q 2) ok.2 l))

theorem size (v : List ℕ) (t : Tree) (f : Form) :
    (v.flatMap (fun d => readers f d t)).length=v.length*slots t := by
  induction v with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,count,ih,List.length_cons,Nat.succ_mul]
    omega

theorem multiplicity (left : 0<S.source.left.slope) (right : 0<S.target.right.slope)
    (p : 0<f.slope) (ok : verify S f t=true) (u v : Finset ℕ)
    (each : ∀ i∈u, ∃ d∈v, Uses f i d t) :
    u.card ≤ v.card*slots t := by
  let l := v.toList.flatMap (fun d => readers f d t)
  have incl : u ⊆ l.toFinset := by
    intro i h
    obtain ⟨d,m,w⟩:=each i h
    exact List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨d,Finset.mem_toList.mpr m,used left right p ok w⟩)
  have e : l.length=v.card*slots t := by
    unfold l
    rw [size,Finset.length_toList]
  have small : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  exact (Finset.card_le_card incl).trans (small.trans_eq e)

theorem frequency (left : 0<S.source.left.slope) (right : 0<S.target.right.slope)
    (inv : Inv P) (ok : verify S ⟨0,1⟩ t=true) (u v : Finset ℕ)
    (miss : ∀ n∈u, ¬Run S.source P n)
    (all : ∀ n∈u, ∀ d, 0<d → d<value S.bound n → ¬Run S.target P d → d∈v) :
    u.card ≤ v.card*slots t := by
  apply multiplicity left right (show 0<(⟨0,1⟩ : Form).slope by decide) ok
  intro i h
  have tr:=PowerPairDirected.failure inv ok i
  rw [show value ⟨0,1⟩ i=i by unfold value;simp] at tr
  obtain ⟨d,a,b,c,m⟩:=tr (miss i h)
  exact ⟨d,all i h d b c m,a⟩

#print axioms factor
#print axioms positive
#print axioms slope
#print axioms exact_index
#print axioms count
#print axioms used
#print axioms size
#print axioms multiplicity
#print axioms frequency
end CollatzConjecture.PowerPairMultiplicity
