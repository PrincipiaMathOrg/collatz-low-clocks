import Collatz.Ledger.HLScopeFactors

/-! # Signed schedules preserve factor counts up to a fixed factor -/

namespace CollatzConjecture.HLScopeFactors

open HLPriority HLScopeFilter HLScopeLagScore HLRestartPrice Finset
open HLScopeRange (Bounded)

variable {x e f w : Seq} {p q : Terms} {D d i j v n k : ℕ}

def out (w : Seq) (i : ℕ) := w (i+1)-w i

def axis (e : Seq) (i j t : ℕ) := (2:ℤ)^(date e (i+t)+date e j)
def obs (D : ℕ) (w e : Seq) (i j t : ℕ) := (D:ℤ)*2^(w (i+t)+date e j)

structure Rule (e w : Seq) (D v : ℕ) (c : ℕ → ℤ) (S : Finset ℕ) : Prop where
  rise : StrictMono w
  pos : D ≠ 0
  last : v ∈ S
  nonzero : c v ≠ 0
  high : ∀ t ∈ S, t ≤ v
  eq : ∀ i j t, ∑ k ∈ S, c k*axis e i j (t+k)=obs D w e i j t

theorem rule (s : Schedule x e p q d D w) :
    ∃ v c S, Rule e w D v c S := by
  obtain ⟨c,S,a,h,t⟩ := HLFlatHeight.representation s
  let v := S.max' a
  have b : v ∈ S := max'_mem _ _
  have dp : D ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 2) s.oddD
  refine ⟨v,c,S,s.inc,dp,b,h _ b,fun _ z => le_max' _ _ z,fun i j r => ?_⟩
  unfold axis obs
  simp only [← Nat.add_assoc i r,pow_add,← mul_assoc,← Finset.sum_mul,t]

variable {c : ℕ → ℤ} {S : Finset ℕ}

theorem axis_eq (h : read e n i=read e n j) (t : ℕ) (v : t ≤ n) :
    axis e i j t=axis e j i t := by
  have p : date e (i+t)+date e j=date e (j+t)+date e i := by
    induction t with
    | zero => exact Nat.add_comm _ _
    | succ t ih =>
      rw [← Nat.add_assoc i t 1,← Nat.add_assoc j t 1,date,date,get h t v]
      omega
  rw [axis,axis,p]

theorem axis_read (h : ∀ t, t ≤ n → axis e i j t=axis e j i t) :
    read e n i=read e n j := by
  have t (a) (v : a ≤ n) : date e (i+a)+date e j=date e (j+a)+date e i :=
    (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (h a v)
  apply agree
  intro m l
  have a := t m l.le
  have b := t (m+1) l
  rw [← Nat.add_assoc i m 1,← Nat.add_assoc j m 1,date,date] at b
  omega

theorem Rule.apply (s : Rule e w D v c S) (t : ℕ)
    (h : ∀ k, k ≤ v → axis e i j (t+k)=axis e j i (t+k)) :
    obs D w e i j t=obs D w e j i t := by
  rw [← s.eq,← s.eq]
  exact sum_congr rfl (fun k m => by rw [h _ (s.high _ m)])

theorem Rule.recover (s : Rule e w D v c S) (t : ℕ)
    (q : obs D w e i j t=obs D w e j i t)
    (h : ∀ k, k < v → axis e i j (t+k)=axis e j i (t+k)) :
    axis e i j (t+v)=axis e j i (t+v) := by
  have g :
      ∑ k ∈ S.erase v, c k*axis e i j (t+k) =
      ∑ k ∈ S.erase v, c k*axis e j i (t+k) := by
    apply sum_congr rfl
    intro k a
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp a
    rw [h k ((s.high _ m).lt_of_ne ne)]
  rw [← s.eq,← s.eq,← Finset.add_sum_erase _ _ s.last,
    ← Finset.add_sum_erase _ (fun k => c k*axis e j i (t+k)) s.last,g] at q
  exact mul_left_cancel₀ s.nonzero (add_right_cancel q)

theorem Rule.reconstruct (s : Rule e w D v c S) (u : read e v i=read e v j)
    (g : read (out w) n i=read (out w) n j) : read e n i=read e n j := by
  have det (t : ℕ) (l : t ≤ n) : obs D w e i j t=obs D w e j i t := by
    induction t with
    | zero =>
      apply s.apply
      intro k p
      rw [Nat.zero_add]
      exact axis_eq u k p
    | succ t ih =>
      have v := get g t l
      have r (a : ℕ) : w (a+t.succ)=w (a+t)+out w (a+t) := by
        rw [← Nat.add_assoc a t 1,out,Nat.add_sub_of_le (s.rise (Nat.lt_succ_self _)).le]
      have q := ih (by omega)
      unfold obs at q ⊢
      rw [r i,r j,v,Nat.add_right_comm (w (i+t)),Nat.add_right_comm (w (j+t)),pow_add,
        pow_add _ (w (j+t)+_),← mul_assoc,← mul_assoc,q]
  apply axis_read
  intro k l
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k v with y|y
    · exact axis_eq u k y
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' y.le
    exact s.recover t (det t (by omega)) (fun r p => ih (t+r) (by omega) (by omega))

theorem Rule.predict (s : Rule e w D v c S) (h : read e (n+v) i=read e (n+v) j) :
    read (out w) n i=read (out w) n j := by
  have a (t) (l : t ≤ n) : w (i+t)+date e j=w (j+t)+date e i := by
    have v := s.apply (i:=i) (j:=j) t (fun k c => axis_eq h (t+k) (by omega))
    have nz : (D:ℤ) ≠ 0 := by exact_mod_cast s.pos
    exact (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (mul_left_cancel₀ nz v)
  apply agree
  intro m l
  have := a m l.le
  have p := a (m+1) l
  rw [← Nat.add_assoc i m 1,← Nat.add_assoc j m 1] at p
  unfold out
  omega

theorem factors (s : Schedule x e p q d D w) (b : Bounded e) :
    ∃ v, ∀ n, count e n ≤ count e v*count (out w) n ∧
      count (out w) n ≤ count e v*count e n := by
  obtain ⟨v,c,S,h⟩ := rule s
  have a : Bounded (out w) := HLScopeRange.output_bounded s b
  refine ⟨v,fun n => ⟨?_,?_⟩⟩
  · have := finite b v
    have := finite a n
    unfold count
    rw [← Nat.card_prod]
    apply code (fun i => (read e v i,read (out w) n i))
    intro i j z
    exact h.reconstruct (congrArg Prod.fst z) (congrArg Prod.snd z)
  have := finite b (n+v)
  have le : count (out w) n ≤ count e (n+v) :=
    code (read e (n+v)) (fun _ _ t => h.predict t)
  rw [Nat.mul_comm]
  exact le.trans (append b n v)

theorem signed (s : Schedule x e p q d D w) (hot : Hot k e) :
    Hot k (out w) := by
  obtain ⟨v,t⟩ := factors s hot.2.1
  exact hot.transport (HLScopeRange.output_bounded s hot.2.1) (fun n => (t n).1)

def hotTest (k : ℕ) : Test where
  holds := Hot k
  tail := fun h i => h.tail i
  signed := fun s h => signed s h

theorem stable (k : ℕ) : HLRestartPrice.Prefix (hotTest k) := fun h i => Hot.cons h i

theorem Hot.retain (h : Hot k e) (p : HLAllPrimes.Preserve e f) : Hot k f :=
  p (hotTest k) (stable k) h

#print axioms Rule.reconstruct
#print axioms Rule.predict
#print axioms factors
#print axioms signed
#print axioms Hot.retain

end CollatzConjecture.HLScopeFactors
