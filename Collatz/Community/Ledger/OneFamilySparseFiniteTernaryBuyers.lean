import Collatz.Community.Ledger.OneFamilySparseTernaryRefinement

namespace CollatzConjecture.OneFamilySparseFiniteTernaryBuyers
open HeightOneTernaryRefinement OneFamilySparseTernaryRefinement TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V)

def buyer (v : ℕ) := 10+144*v

/-- Both original incoming prices, their own clocks and the actual original buyer comparison. -/
def FundedAt (v l u : ℕ) : Prop :=
  IncomingAt 18 l (buyer v) (buyer v) ∧ IncomingAt 18 u (buyer v) (9*buyer v-1) ∧
  ¬ TriplingFullHorizonResidual.Residual4 (buyer v) ∧
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith V P (buyer v) → Q P (buyer v)

/-- One more trit skips the sole possible original residual buyer in the fixed-clock theorem. -/
theorem every_progression_outside (v d : ℕ) (pd : 0 < d) :
    ∃ h r, r < 3^h ∧ ∃ l u, ∀ j, FundedAt (v+d*(r+3^h*j)) l u := by
  obtain ⟨e,g,eg,ug⟩ := factor_stride (144*d) (by omega)
  have pg : 0 < g := by
    by_contra! bad
    have g0 : g=0 := by omega
    simp [g0] at eg
    omega
  obtain ⟨a,ha,l,u,hl,hu,ports⟩ := both_ports_at (10+144*v) g e 18 (by omega) (by omega) ug
  let w := width e 18
  let p := 3^w
  change a<p at ha
  refine ⟨w+1,a+p,?_,l,u,?_⟩
  · rw [pow_succ];change a+p<p*3;omega
  intro j
  let z := 1+3*j
  let t := v+d*((a+p)+3^(w+1)*j)
  have value : buyer t=10+144*v+3^e*g*(a+p*z) := by
    dsimp only [buyer,t,z,p]
    rw [←eg,pow_succ];ring
  have agrees : buyer t = (10+144*v+3^e*g*a)+3^(e+w)*g*z := by
    rw [value,pow_add];dsimp only [p];ring
  have hit := ports z
  change IncomingAt 18 l (10+144*v+3^e*g*(a+p*z)) (10+144*v+3^e*g*(a+p*z)) ∧
    IncomingAt 18 u (10+144*v+3^e*g*(a+p*z)) (9*(10+144*v+3^e*g*(a+p*z))-1) at hit
  rw [←value] at hit
  refine ⟨hit.1,hit.2,?_,?_⟩
  · intro res
    have zero : z=0 := fixed_clocks_first (k:=18) pg agrees hl hu hit.1 hit.2 res
    dsimp only [z] at zero
    omega
  · intro P inv below
    obtain ⟨lo,hi⟩ := payment inv below hit.1 hit.2
    exact lo.trans hi.symm

/-- All listed positive-stride buyers have both original prices on the very same ternary
    progression. Each row keeps its own pair of clocks. The least lift is included. -/
theorem simultaneous (rows : List (ℕ × ℕ)) (positive : ∀ row∈rows, 0 < row.2)
    (a d : ℕ) (pd : 0 < d) :
    ∃ h r, r < 3^h ∧ ∀ row∈rows, ∃ l u, ∀ j,
      FundedAt (row.1+row.2*(a+d*(r+3^h*j))) l u := by
  induction rows generalizing a d with
  | nil => exact ⟨0,0,by decide,by simp⟩
  | cons i rest ih =>
    have pi := positive i List.mem_cons_self
    obtain ⟨e,r,hr,l,u,first⟩ := every_progression_outside (i.1+i.2*a) (i.2*d) (Nat.mul_pos pi pd)
    have tail := ih (fun k hk => positive k (List.mem_cons_of_mem _ hk))
      (a+d*r) (d*3^e) (Nat.mul_pos pd (Nat.pow_pos (by decide)))
    obtain ⟨f,s,hs,later⟩ := tail
    refine ⟨e+f,r+3^e*s,?_,?_⟩
    · calc
        r+3^e*s < 3^e+3^e*s := Nat.add_lt_add_right hr _
        _ = 3^e*(s+1) := by ring
        _ ≤ 3^e*3^f := Nat.mul_le_mul_left _ hs
        _ = 3^(e+f) := (pow_add _ _ _).symm
    intro row mem
    rcases List.mem_cons.mp mem with same|rem
    · subst row
      refine ⟨l,u,?_⟩
      intro j
      rw [show i.1+i.2*(a+d*(r+3^e*s+3^(e+f)*j))=
        (i.1+i.2*a)+(i.2*d)*(r+3^e*(s+3^f*j)) by rw [pow_add];ring]
      exact first _
    · obtain ⟨l',u',more⟩ := later row rem
      refine ⟨l',u',?_⟩
      intro j
      rw [show a+d*(r+3^e*s+3^(e+f)*j)=(a+d*r)+(d*3^e)*(s+3^f*j) by rw [pow_add];ring]
      exact more j

/-- A constant buyer appears unchanged on every refinement. The condition below is both
    necessary and sufficient when the family is allowed to contain zero strides. -/
theorem simultaneous_iff_constants (rows : List (ℕ × ℕ)) (a d : ℕ) (pd : 0 < d) :
    (∃ h r, r < 3^h ∧ ∀ row∈rows, ∃ l u, ∀ j,
      FundedAt (row.1+row.2*(a+d*(r+3^h*j))) l u) ↔
    (∀ row∈rows, row.2=0 → ∃ l u, FundedAt row.1 l u) := by
  constructor
  · rintro ⟨h,r,_,claims⟩ row mem zero
    obtain ⟨l,u,all⟩ := claims row mem
    exact ⟨l,u,by simpa [zero] using all 0⟩
  · intro constants
    let varying := rows.filter (fun row => decide (0 < row.2))
    have positive : ∀ row∈varying, 0 < row.2 := by
      intro row mem
      exact of_decide_eq_true (List.mem_filter.mp mem).2
    obtain ⟨h,r,hr,all⟩ := simultaneous varying positive a d pd
    refine ⟨h,r,hr,?_⟩
    intro row mem
    by_cases zero : row.2=0
    · obtain ⟨l,u,hit⟩ := constants row mem zero
      exact ⟨l,u,fun j => by simpa [zero] using hit⟩
    · exact all row (List.mem_filter.mpr ⟨mem,decide_eq_true (by omega)⟩)

#print axioms simultaneous_iff_constants
#print axioms every_progression_outside
#print axioms simultaneous
end CollatzConjecture.OneFamilySparseFiniteTernaryBuyers
