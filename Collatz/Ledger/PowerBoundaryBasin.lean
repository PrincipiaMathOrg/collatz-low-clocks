import Collatz.Ledger.PowerBoundaryCollect
import Collatz.Ledger.PowerBoundaryBinary
import Collatz.Ledger.MazurPredecessorDensity

/-!
# From a binary limiting label on the progression to a single basin

On odd starts the two label sequences agree. Even starts can be
halved exactly. This forces a fixed drop of the ordinary proportion
at every late scale if it has a positive lower bound but the
progression proportion vanishes.
-/
namespace CollatzConjecture.PowerBoundaryBasin
open Filter PowerBoundaryVariation PowerBoundaryMeans
open PowerBoundaryCollect (tally as_card)
open PowerBoundaryQuartet (total mark line halves)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 48000000
set_option maxRecDepth 68000
variable {P : ℕ → Prop}

def starts (P : ℕ → Prop) : ℕ → ℕ := tally (fun i => P (i+1))
def top (P : ℕ → Prop) : ℕ → Prop := fun n => ¬P n

theorem invert (inv : Inv P) : Inv (top P) := fun n => not_congr (inv n)

theorem complement (P : ℕ → Prop) (n : ℕ) :
    A (top P) n + A P n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : g (top P) n + g P n=1 := by
      by_cases h : P (1+3*n) <;> simp [g,line,top,mark,h]
    change A (top P) n + g (top P) n + (A P n+g P n)=n+1
    omega

theorem other_zero (l : Tendsto (mass (A P)) atTop (𝓝 1)) :
    Tendsto (mass (A (top P))) atTop (𝓝 0) := by
  have v:=l.const_sub (1:ℝ)
  rw [sub_self] at v
  apply v.congr'
  filter_upwards with j
  have e : (A (top P) (4^j):ℝ)+A P (4^j)=4^j := by exact_mod_cast complement P (4^j)
  unfold mass
  field_simp
  linarith

theorem ordinary (P : ℕ → Prop) (n : ℕ) :
    positiveStartsFraction P n = (starts P n:ℝ)/n := by
  rw [starts,as_card]
  rfl

theorem odd_label (inv : Inv P) (n : ℕ) : mark (P (2*n+1))=g P (2*n+1) := by
  have h:=inv (2*n+1)
  have o : ¬Even (2*n+1) := by rintro ⟨x,hx⟩;omega
  rw [shortcutStep,ite_eq_right o,show (3*(2*n+1)+1)/2=3*n+2 by omega] at h
  rw [g,line,show 1+3*(2*n+1)=2*(3*n+2) by omega,propext (halves inv _),propext h]

theorem pair (inv : Inv P) (n : ℕ) : starts P (2*n) ≤ starts P n + A P (2*n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change starts P (2*n)+mark (P (2*n+1))+mark (P (2*n+1+1)) ≤
      starts P n+mark (P (n+1))+(A P (2*n)+g P (2*n)+g P (2*n+1))
    rw [odd_label inv,show 2*n+1+1=2*(n+1) by omega,propext (halves inv _)]
    omega

theorem quadruple_starts (inv : Inv P) (n : ℕ) :
    starts P (4*n) ≤ starts P n+2*A P (4*n) := by
  have h:=pair inv (2*n)
  have z:=pair inv n
  have l : A P (2*n) ≤ A P (4*n) := mono _ (by omega)
  rw [show 2*(2*n)=4*n by omega] at h
  omega

theorem shrink (inv : Inv P) (j : ℕ) :
    mass (starts P) (j+1) ≤ mass (starts P) j/4 + 2*mass (A P) (j+1) := by
  have e : (starts P (4*4^j):ℝ) ≤ starts P (4^j) + 2*(A P (4*4^j):ℝ) := by
    exact_mod_cast quadruple_starts inv (4^j)
  unfold mass
  rw [pow_succ',pow_succ']
  field_simp
  linarith

theorem impossible (inv : Inv P) (l : Tendsto (mass (A P)) atTop (𝓝 0))
    {δ : ℝ} (pos : 0<δ) {b : ℕ} (lo : ∀ n ≥ b, δ ≤ positiveStartsFraction P n) :
    False := by
  have u : ∀ᶠ j in atTop, δ ≤ mass (starts P) j := by
    have grow : Tendsto (fun j : ℕ => (4:ℕ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    filter_upwards [grow.eventually (eventually_ge_atTop b)] with j hj
    simpa [ordinary,mass] using lo (4^j) hj
  have v : ∀ᶠ j in atTop, mass (A P) (j+1)<δ/8 :=
    (l.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m,hm⟩:=eventually_atTop.1 (u.and v)
  have t (r : ℕ) : mass (starts P) (m+r)+(r:ℝ)*(δ/2) ≤ mass (starts P) m := by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨a,c⟩:=hm (m+r) (by omega)
      rw [←Nat.add_assoc,Nat.cast_succ]
      linarith [shrink inv (m+r)]
  obtain ⟨r,hr⟩:=exists_nat_gt (mass (starts P) m / (δ/2))
  have h:=(div_lt_iff₀ (by positivity)).mp hr
  linarith [t r,mass_nonneg (starts P) (m+r)]

theorem basin (s : Small (D ReachesOne)) (n : ℕ) (hn : 0<n) : ReachesOne n := by
  by_contra bad
  rcases PowerBoundaryBinary.dichotomy invariant s with h|h
  · obtain ⟨δ,d,b,l⟩:=positiveUnitPredecessorMass_fromMazur 1 (by decide) (by decide)
    exact impossible invariant h d l
  obtain ⟨δ,d,b,l⟩:=badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn bad
  exact impossible (invert invariant) (other_zero h) d l

#print axioms invert
#print axioms complement
#print axioms other_zero
#print axioms ordinary
#print axioms odd_label
#print axioms pair
#print axioms quadruple_starts
#print axioms shrink
#print axioms impossible
#print axioms basin
end
end CollatzConjecture.PowerBoundaryBasin
