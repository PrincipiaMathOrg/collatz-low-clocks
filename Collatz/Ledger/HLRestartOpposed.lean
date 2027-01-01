import Collatz.Ledger.HLRestartCone
import Collatz.Ledger.HLRestartCrowd

/-!
# Exponential families separated until the horizon

At every phase in a long interval, two whole families at
an identical prescribed score give opposite two-gap answers
at a common future phase.
-/

namespace CollatzConjecture.HLRestartOpposed

open Function Erdos1135.Tao HLPhaseBudget HLRestartCone HLRestartCrowd
open HLRestartRaise (View)

variable {a x y k t B H m r s z j i : ℕ} {b : ℤ} {v : ℝ} {P : Prop} {n d : Seq}

def Many (a : ℕ) (b : ℤ) (v : ℝ) (k B m r : ℕ) (P : Prop) : Prop :=
  ∃ w : Family m r → ℕ, Injective w ∧ ∀ q,
    Point a b (w q) ∧ K (w q)=v ∧ (View B (syracuse^[k] (w q)) ↔ P)

def Opposed (a : ℕ) (b : ℤ) (v : ℝ) (k B m r : ℕ) : Prop :=
  Many a b v k B m r True ∧ Many a b v k B m r False

theorem path (q : Path x y r H) (p : Point a (b+r) y)
    (u : HasUnboundedOrbit a) : Point a b x ∧ K x=(2^H/3^r)*K y := by
  obtain ⟨_,t,c,_⟩ := ticks q.odd r
  have v : ShortcutOddOffset a x b := by
    apply (shortcutOddOffset_iff_of_iterate (clock x r)).mp
    rw [t,c,q.hit]
    exact p.phase
  have g := shortcutLimitScore_iterate_eq_gain_mul q.odd.pos (v.hasUnboundedOrbit u)
    (clock x r)
  rw [t,c,q.time,q.hit] at g
  refine ⟨⟨q.odd,q.unit,v⟩,?_⟩
  change K y=3^r/2^H*K x at g
  rw [g]
  field_simp

theorem pull (p : Point a (b+↑(r+2)) y) (u : HasUnboundedOrbit a) (l : 6*m*r+13 ≤ H)
    (h : View B (syracuse^[k] y) ↔ P) :
    Many a b (2^H/3^(r+2)*K y) (k+(r+2)) B m r P := by
  obtain ⟨w,z,f⟩ := HLRestartCrowd.family p.odd p.unit m r l
  refine ⟨w,z,fun i => ⟨(path (f i) p u).1,(path (f i) p u).2,?_⟩⟩
  rwa [iterate_add_apply,(f i).hit]

#print axioms path
#print axioms pull

theorem widen (g : Both a b v k B) (u : HasUnboundedOrbit a) (l : 2 ≤ B)
    (e : r+2 ≤ k) (q : 6*m*r+15 ≤ z+r) :
    Opposed a b (2^z*v) k B m r := by
  obtain ⟨s,w,x,y,p,t,c,d,f,h⟩ := (g.forward u l (r+2) e).units u l
  let H := z+(r+2)-2*s
  have hl : 6*m*r+13 ≤ H := by unfold H; omega
  have fit : (2:ℝ)^H/3^(r+2)*(4^s*((3/2)^(r+2)*v))=2^z*v := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,div_pow]
    have main : (2:ℝ)^H*2^(2*s)=2^z*2^(r+2) := by
      rw [←pow_add,←pow_add,show H+2*s=z+(r+2) by unfold H; omega]
    field_simp
    linear_combination v*main
  have p₁ := pull p u hl (iff_true_intro f)
  have p₂ := pull t u hl (iff_false_intro h)
  rw [c,fit,Nat.sub_add_cancel e] at p₁
  rw [d,fit,Nat.sub_add_cancel e] at p₂
  exact ⟨p₁,p₂⟩

theorem interval (g : Both a b v k B) (u : HasUnboundedOrbit a) (l : 2 ≤ B)
    (i : ℕ) (e : i+r+2 ≤ k) (q : 6*m*r+15 ≤ z+r) :
    Opposed a (b+i) (2^z*((3/2)^i*v)) (k-i) B m r :=
  widen (g.forward u l i (by omega)) u l (by omega) q

theorem actual (r₀ : Row a b n d) (p : Point a (b+i) y) :
    ∃ M : ℕ, ∀ k t : ℕ, M ≤ k+t →
      2*t+6 < syracuseExponent (syracuse^[k+t+1] y) →
      ∃ j, i ≤ j ∧ j ≤ i+k ∧
        ∀ h r m z : ℕ, h+r+2 ≤ i+k+t-j → 6*m*r+15 ≤ z+r →
          Opposed a (b+j+h) (2^z*((3/2)^h*K (n j))) (i+k+t-j-h) (2*t+4) m r := by
  obtain ⟨M,w⟩ := HLRestartCone.actual r₀ p
  refine ⟨M,fun k t u g => ?_⟩
  obtain ⟨j,l,z,v⟩ := w k t u g
  exact ⟨j,l,z,fun h _ _ _ e q => interval v r₀.escape (by omega) h e q⟩

#print axioms widen
#print axioms interval
#print axioms actual

end CollatzConjecture.HLRestartOpposed
