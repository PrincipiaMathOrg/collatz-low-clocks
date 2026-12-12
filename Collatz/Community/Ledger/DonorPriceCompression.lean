import Collatz.Community.Ledger.RepricingEquivalence
namespace CollatzConjecture.DonorPriceCompression
open TwoHelperRankReplay (Q)
open TriplingRankWall (Uniform)

def price (S : ℕ→Prop) [DecidablePred S] (f W : ℕ→ℕ) (x : ℕ) :=
  if S x then W (f x)+1 else W x

def Cheaper (S : ℕ→Prop) (f W : ℕ→ℕ) := ∀ x,S x→W (f x)<W x

def Eligible (S : ℕ→Prop) (f : ℕ→ℕ) := ∀ x,S x→0<f x ∧ f x%9=1

def Transport (S : ℕ→Prop) (f : ℕ→ℕ) := ∀ (P : ℕ→Prop), (∀ n,P n↔P (shortcutStep n)) →
  ∀ x,S x→Q P (f x)→Q P x

theorem decreases {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ}
    (old : Cheaper S f W) (x : ℕ) : price S f W x≤W x := by
  by_cases hit : S x
  · simpa [price,hit] using Nat.succ_le_of_lt (old x hit)
  · simp [price,hit]

theorem preserved {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ}
    (old : Cheaper S f W) : Cheaper S f (price S f W) := by
  intro x hit
  calc
    price S f W (f x) ≤ W (f x) := decreases old _
    _ < price S f W x := by simp [price,hit]

theorem marked {S : ℕ→Prop} {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) {x : ℕ} (hit : S x) : Uniform W x := by
  intro P inv below
  exact transport P inv x hit (below (f x) (eligible x hit).1 (eligible x hit).2 (old x hit))

theorem off_budget {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x : ℕ} (off : ¬S x) :
    TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith (price S f W) P x :=
  RepricingEquivalence.off_budget (fun _ h=>ite_eq_right h)
    (fun _ h=>marked old eligible transport h P inv)
    (fun _ h=>marked (preserved old) eligible transport h P inv) off

theorem uniform {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) (x : ℕ) :
    Uniform W x ↔ Uniform (price S f W) x :=
  RepricingEquivalence.uniform (fun _ h=>ite_eq_right h)
    (fun _ h=>marked old eligible transport h)
    (fun _ h=>marked (preserved old) eligible transport h) x

def rounds (S : ℕ→Prop) [DecidablePred S] (f W : ℕ→ℕ) : ℕ→(ℕ→ℕ)
  | 0=>W
  | k+1=>price S f (rounds S f W k)

theorem all_cheaper {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ}
    (old : Cheaper S f W) (k : ℕ) : Cheaper S f (rounds S f W k) := by
  induction k with
  | zero => exact old
  | succ k ih => exact preserved ih

theorem all_uniform {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) (k x : ℕ) :
    Uniform W x ↔ Uniform (rounds S f W k) x := by
  induction k with
  | zero=>exact Iff.rfl
  | succ k prior=>exact prior.trans (uniform (all_cheaper old k) eligible transport x)

theorem all_budgets {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x : ℕ} (off : ¬S x) (k : ℕ) :
    TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith (rounds S f W k) P x := by
  induction k with
  | zero=>exact Iff.rfl
  | succ k prior=>exact prior.trans (off_budget (all_cheaper old k) eligible transport inv off)


theorem rounds_outside {S : ℕ→Prop} [DecidablePred S] (f W : ℕ→ℕ) {x : ℕ} (off : ¬S x)
    (k : ℕ) : rounds S f W k x=W x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [rounds,price,ite_eq_right off] using ih

/-- A caller's own original natural price is a bound on the required number of rounds. -/
theorem stationary {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (x n : ℕ) (enough : W x≤n) : rounds S f W n x=rounds S f W (W x) x := by
  suffices all : ∀ j a, W a = j → ∀ k, j ≤ k → rounds S f W k a = rounds S f W j a from
    all (W x) x rfl n enough
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro a eq k cap
    by_cases hit : S a
    · have small : W (f a)<j := by simpa only [←eq] using old a hit
      have ej : j=(j-1)+1 := by omega
      have ek : k=(k-1)+1 := by omega
      have p:=ih (W (f a)) small (f a) rfl (k-1) (by omega)
      have q:=ih (W (f a)) small (f a) rfl (j-1) (by omega)
      calc
        rounds S f W k a=rounds S f W (k-1) (f a)+1 := by
          conv_lhs => rw [ek]; simp only [rounds,price,ite_eq_left hit]
        _ = rounds S f W (j-1) (f a)+1 := congrArg (fun m : ℕ=>m+1) (p.trans q.symm)
        _ = rounds S f W j a := by
          conv_rhs => rw [ej]; simp only [rounds,price,ite_eq_left hit]
    · rw [rounds_outside _ _ hit,rounds_outside _ _ hit]

def best (S : ℕ→Prop) [DecidablePred S] (f W : ℕ→ℕ) (x : ℕ) := rounds S f W (W x) x

theorem fixed_edge {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    {x : ℕ} (hit : S x) : best S f W x=best S f W (f x)+1 := by
  have small:=old x hit
  have eq : W x=(W x-1)+1 := by omega
  unfold best
  calc
    rounds S f W (W x) x=rounds S f W (W x-1) (f x)+1 := by
      conv_lhs => rw [eq]; simp only [rounds,price,ite_eq_left hit]
    _ = _ := congrArg (fun m : ℕ=>m+1) (stationary old (f x) (W x-1) (by omega))

theorem fixed_cheaper {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W) :
    Cheaper S f (best S f W) := by
  intro x hit
  rw [fixed_edge old hit]
  omega

/-- Outside lower bounds and strict prices on all indicated donor edges force this pointwise minimum. -/
theorem least {S : ℕ→Prop} [DecidablePred S] {f W U : ℕ→ℕ} (old : Cheaper S f W)
    (admissible : Cheaper S f U) (outside : ∀ n,¬S n→W n≤U n) (x : ℕ) : best S f W x≤U x := by
  suffices all : ∀ j a,W a=j→best S f W a≤U a from all (W x) x rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro a eq
    by_cases hit : S a
    · have small : W (f a)<j := by simpa only [←eq] using old a hit
      have smaller:=ih _ small (f a) rfl
      have next:=admissible a hit
      rw [fixed_edge old hit]
      omega
    · simpa only [best,rounds_outside _ _ hit] using outside a hit

theorem best_uniform {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) (x : ℕ) :
    Uniform W x ↔ Uniform (best S f W) x :=
  RepricingEquivalence.uniform (fun _ h=>rounds_outside _ _ h _)
    (fun _ h=>marked old eligible transport h)
    (fun _ h=>marked (fixed_cheaper old) eligible transport h) x

theorem best_budgets {S : ℕ→Prop} [DecidablePred S] {f W : ℕ→ℕ} (old : Cheaper S f W)
    (eligible : Eligible S f) (transport : Transport S f) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n)) {x : ℕ} (off : ¬S x) :
    TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith (best S f W) P x :=
  RepricingEquivalence.off_budget (fun _ h=>rounds_outside _ _ h _)
    (fun _ h=>marked old eligible transport h P inv)
    (fun _ h=>marked (fixed_cheaper old) eligible transport h P inv) off


/-- This evaluator stops immediately at an unmarked donor, even when the supplied fuel is large. -/
def walk (S : ℕ→Prop) [DecidablePred S] (f W : ℕ→ℕ) : ℕ→ℕ→ℕ
  | 0,x=>W x
  | k+1,x=>if S x then walk S f W k (f x)+1 else W x

theorem walk_eq {S : ℕ→Prop} [DecidablePred S] (f W : ℕ→ℕ) (k x : ℕ) :
    walk S f W k x=rounds S f W k x := by
  induction k generalizing x with
  | zero=>rfl
  | succ k ih=>
    by_cases hit : S x
    · simp only [walk,rounds,price,ite_eq_left hit,ih]
    · rw [rounds_outside _ _ hit];simp only [walk,ite_eq_right hit]

theorem evaluate {S : ℕ→Prop} [DecidablePred S] (f W : ℕ→ℕ) (x : ℕ) :
    walk S f W (W x) x=best S f W x := walk_eq _ _ _ _

#print axioms evaluate

#print axioms stationary
#print axioms fixed_edge
#print axioms least
#print axioms best_uniform
#print axioms best_budgets

#print axioms decreases
#print axioms preserved
#print axioms all_cheaper
#print axioms all_uniform
#print axioms all_budgets
end CollatzConjecture.DonorPriceCompression
