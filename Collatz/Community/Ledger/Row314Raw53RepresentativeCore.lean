import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314Raw53RepresentativeCore
open Row314Raw53Original6696 (Guard)
open Row314Raw53NativePhases (raw)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginalClient (Witness)
open Row314RunOneSourceOriginal (stock)
open HeightOneJacobiChargeSeries (observed atCharge)

structure Chart where
  g : Guard
  clock : ℕ
  shape : ℕ × ℕ
  first : ℕ
  trits : ℕ

abbrev source (s : ℕ) := 273737926450+990677827584*s
abbrev issuer (c : Chart) (k : ℕ) := source (raw c.g.nativeRow k)
abbrev base (c : Chart) := source c.g.nativeRow.2.1
abbrev rate (c : Chart) := 990677827584*c.g.nativeRow.2.2
abbrev x (c : Chart) (k : ℕ) := c.first+3^c.trits*k
abbrev upper (p : ℕ × ℕ) (X : ℕ) := p.1*X-p.2

def check (c : Chart) : Bool := decide
  (c.shape.2 ≤ c.shape.1*c.first ∧
   Row314AffineWordReplay.run c.clock (base c) (rate c) = some (c.first,3^c.trits) ∧
   Row314AffineWordReplay.run c.clock (9*base c-1) (9*rate c) =
     some (upper c.shape c.first,c.shape.1*3^c.trits))

theorem physical (c : Chart) (ok : check c=true) (k : ℕ) :
    shortcutStep^[c.clock] (issuer c k)=x c k ∧
    shortcutStep^[c.clock] (9*issuer c k-1)=upper c.shape (x c k) := by
  obtain ⟨valid,left,right⟩ := of_decide_eq_true ok
  have original : issuer c k=base c+rate c*k := by
    change 273737926450+990677827584*(c.g.nativeRow.2.1+c.g.nativeRow.2.2*k)=_
    unfold base rate source
    ring
  have positive : 1 ≤ 9*base c := by unfold base source; omega
  have u : 9*issuer c k-1=(9*base c-1)+(9*rate c)*k := by
    rw [original,Nat.mul_add,←Nat.mul_assoc 9];omega
  have target : upper c.shape (x c k)=upper c.shape c.first+(c.shape.1*3^c.trits)*k := by
    unfold upper x
    rw [Nat.mul_add,←Nat.mul_assoc c.shape.1];omega
  rw [u,original,target]
  exact ⟨Row314AffineWordReplay.sound _ _ _ _ _ left k,Row314AffineWordReplay.sound _ _ _ _ _ right k⟩

theorem meets_after (a b h : ℕ) : Meets (shortcutStep^[h] a) b ↔ Meets a b := by
  constructor
  · rintro ⟨i,j,eqn⟩
    exact ⟨i+h,j,by simpa only [Function.iterate_add_apply] using eqn⟩
  · rintro ⟨i,j,eqn⟩
    refine ⟨i,h+j,?_⟩
    calc
      shortcutStep^[i] (shortcutStep^[h] a) = shortcutStep^[i+h] a := by rw [Function.iterate_add_apply]
      _ = shortcutStep^[h+i] a := by rw [Nat.add_comm i h]
      _ = shortcutStep^[h+j] b := by simp only [Function.iterate_add_apply,eqn]

/-- The tariff continues to be expressed in units of the actual original source. -/
def Payment (p : ℕ × ℕ) (X S : ℕ) : Prop := ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d<2^65*S ∧
    ((Meets X d ∧ Meets (upper p X) (9*d-1)) ∨ (Meets X (9*d-1) ∧ Meets (upper p X) d))

theorem payment_iff (c : Chart) (ok : check c=true) (k : ℕ) :
    Payment c.shape (x c k) (issuer c k) ↔ Witness (issuer c k) := by
  obtain ⟨lo,hi⟩ := physical c ok k
  unfold Payment Row314RunOneSourceOriginalClient.Witness
  rw [←hi,←lo]
  simp only [meets_after]

def Reads (c : Chart) (X : ℕ) : Prop := observed (PowerSeries.coeff X (atCharge c.first)) (3^c.trits)

theorem reads_iff (c : Chart) (X : ℕ) : Reads c X ↔ ∃ k, X=x c k := by
  unfold Reads
  rw [HeightOneJacobiChargeSeries.observed_iff]
  simpa only [pow_zero,one_mul,x] using HeightOneBuyerCoefficient.selected_iff X c.first 0 c.trits

def parameter (c : Chart) (X : ℕ) := (X-c.first)/3^c.trits

theorem recover (c : Chart) (k : ℕ) : parameter c (x c k)=k := by
  simp [parameter,x]

theorem original (c : Chart) (member : c.g ∈ Row314Raw53Original6696.guards) (k : ℕ)
    (pay : Witness (issuer c k)) {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Raw53Original6696.signedBuyer c.g k)) :
    ThreeLowPairRank.Q P (Row314Raw53Original6696.signedBuyer c.g k) := by
  rw [Row314Raw53Original6696.same_buyer c.g member] at prior ⊢
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*raw c.g.nativeRow k) _ inv prior
  intro h t addr phase
  have eqn : t=raw c.g.nativeRow k := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr (Row314RunOneSourceOriginalClient.selected_stock _) pay

#print axioms physical
#print axioms payment_iff
#print axioms reads_iff
#print axioms original
end CollatzConjecture.Row314Raw53RepresentativeCore
