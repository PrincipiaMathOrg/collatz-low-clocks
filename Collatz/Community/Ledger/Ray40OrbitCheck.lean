import Collatz.Community.Ledger.RayFortyReturns

/- Small closed arithmetic certificates for long affine comparisons
on ray 40. Carry the slope numerically and never ask kernel reduction
to unfold an orbit through the decidability of Even. -/
namespace CollatzConjecture.Ray40OrbitCheck
open Function
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x,s,y,t => (x==y && s==t)
  | n+1,x,s,y,t => if x%2=0 then check n (x/2) s y t
      else check n ((3*x+1)/2) (3*s) y t

theorem sound {n x s y t : ℕ} (ok : check n x s y t=true) :
    shortcutStep^[n] x=y ∧ shortcutSlope n x*s=t := by
  induction n generalizing x s with
  | zero => simpa [check,shortcutSlope] using ok
  | succ n ih =>
    rw [iterate_succ_apply,shortcutSlope]
    by_cases e : Even x
    · have ee := Nat.even_iff.mp e
      rw [check,ite_eq_left ee] at ok
      simpa only [shortcutStep,ite_eq_left e,one_mul] using ih ok
    · have ne : x%2≠0 := fun h => e (Nat.even_iff.mpr h)
      rw [check,ite_eq_right ne] at ok
      obtain ⟨a,b⟩ := ih ok
      constructor
      · simpa only [shortcutStep,ite_eq_right e] using a
      · simpa only [shortcutStep,ite_eq_right e,mul_assoc,mul_left_comm,
          mul_comm] using b

-- Preserve the parameters during unification. Eagerly reducing the
-- check of a completely assembled orbit would duplicate all its work.
structure Cert (n x s y t : ℕ) : Prop where
  ok : check n x s y t=true

theorem translate {n x s y t : ℕ} (ok : Cert n x s y t) (u : ℕ) :
    shortcutStep^[n] (x+2^n*(s*u))=y+t*u := by
  obtain ⟨a,b⟩ := sound ok.ok
  rw [shortcutIterate_add_pow,a,←Nat.mul_assoc,b]

private theorem concatCheck {n m x s y t z v : ℕ} (a : check n x s y t=true)
    (b : check m y t z v=true) : check (n+m) x s z v=true := by
  induction n generalizing x s with
  | zero =>
    simp [check] at a
    obtain ⟨rfl,rfl⟩ := a
    simpa using b
  | succ n ih =>
    rw [check] at a
    rw [Nat.succ_add,check]
    by_cases h : x%2=0
    · rw [ite_eq_left h] at a ⊢
      exact ih a
    · rw [ite_eq_right h] at a ⊢
      exact ih a

theorem glue {n m x s y t z v : ℕ} (a : Cert n x s y t)
    (b : Cert m y t z v) : Cert (n+m) x s z v :=
  ⟨concatCheck a.ok b.ok⟩

-- Three fixed-budget comparisons of n-16d4ab341c.
theorem lowerV : Cert 129 1460530 1 2 4710128697246244834921603689 := by
  have t0 : Cert 14 1460530 1 21662 243 := ⟨by decide +kernel⟩
  have t1 : Cert 14 21662 243 964 177147 := ⟨by decide +kernel⟩
  have t2 : Cert 14 964 177147 5 14348907 := ⟨by decide +kernel⟩
  have t3 : Cert 14 5 14348907 1 10460353203 := ⟨by decide +kernel⟩
  have t4 : Cert 14 1 10460353203 1 22876792454961 := ⟨by decide +kernel⟩
  have t5 : Cert 14 1 22876792454961 1 50031545098999707 := ⟨by decide +kernel⟩
  have t6 : Cert 14 1 50031545098999707 1 109418989131512359209 := ⟨by decide +kernel⟩
  have t7 : Cert 14 1 109418989131512359209 1 239299329230617529590083 := ⟨by decide +kernel⟩
  have t8 : Cert 14 1 239299329230617529590083 1 523347633027360537213511521 := ⟨by decide +kernel⟩
  have t9 : Cert 3 1 523347633027360537213511521 2 4710128697246244834921603689 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 (glue t6 (glue t7 (glue t8 t9)))))))))
  exact proof

theorem upperV : Cert 129 13144769 1 2 92709463147897837085761925410587 := by
  have t0 : Cert 14 13144769 1 584873 729 := ⟨by decide +kernel⟩
  have t1 : Cert 14 584873 729 234214 4782969 := ⟨by decide +kernel⟩
  have t2 : Cert 14 234214 4782969 93797 31381059609 := ⟨by decide +kernel⟩
  have t3 : Cert 14 93797 31381059609 4175 22876792454961 := ⟨by decide +kernel⟩
  have t4 : Cert 14 4175 22876792454961 5021 450283905890997363 := ⟨by decide +kernel⟩
  have t5 : Cert 14 5021 450283905890997363 6038 8862938119652501095929 := ⟨by decide +kernel⟩
  have t6 : Cert 14 6038 8862938119652501095929 809 19383245667680019896796723 := ⟨by decide +kernel⟩
  have t7 : Cert 14 809 19383245667680019896796723 325 127173474825648610542883299603 := ⟨by decide +kernel⟩
  have t8 : Cert 14 325 127173474825648610542883299603 5 30903154382632612361920641803529 := ⟨by decide +kernel⟩
  have t9 : Cert 3 5 30903154382632612361920641803529 2 92709463147897837085761925410587 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 (glue t6 (glue t7 (glue t8 t9)))))))))
  exact proof

theorem lowerW : Cert 123 12685035826 1 1 523347633027360537213511521 := by
  have t0 : Cert 14 12685035826 1 188138654 243 := ⟨by decide +kernel⟩
  have t1 : Cert 14 188138654 243 75340439 1594323 := ⟨by decide +kernel⟩
  have t2 : Cert 14 75340439 1594323 10056737 3486784401 := ⟨by decide +kernel⟩
  have t3 : Cert 14 10056737 3486784401 36245150 205891132094649 := ⟨by decide +kernel⟩
  have t4 : Cert 14 36245150 205891132094649 4838144 450283905890997363 := ⟨by decide +kernel⟩
  have t5 : Cert 14 4838144 450283905890997363 23921 36472996377170786403 := ⟨by decide +kernel⟩
  have t6 : Cert 14 23921 36472996377170786403 1066 26588814358957503287787 := ⟨by decide +kernel⟩
  have t7 : Cert 14 1066 26588814358957503287787 17 6461081889226673298932241 := ⟨by decide +kernel⟩
  have t8 : Cert 11 17 6461081889226673298932241 1 523347633027360537213511521 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 (glue t6 (glue t7 t8))))))))
  exact proof

theorem upperW : Cert 123 114165322433 1 2 174449211009120179071170507 := by
  have t0 : Cert 14 114165322433 1 5079743657 729 := ⟨by decide +kernel⟩
  have t1 : Cert 14 5079743657 729 6102575344 14348907 := ⟨by decide +kernel⟩
  have t2 : Cert 14 6102575344 14348907 814595480 31381059609 := ⟨by decide +kernel⟩
  have t3 : Cert 14 814595480 31381059609 1342412 847288609443 := ⟨by decide +kernel⟩
  have t4 : Cert 14 1342412 847288609443 179192 1853020188851841 := ⟨by decide +kernel⟩
  have t5 : Cert 14 179192 1853020188851841 71761 12157665459056928801 := ⟨by decide +kernel⟩
  have t6 : Cert 14 71761 12157665459056928801 9580 26588814358957503287787 := ⟨by decide +kernel⟩
  have t7 : Cert 14 9580 26588814358957503287787 1280 58149737003040059690390169 := ⟨by decide +kernel⟩
  have t8 : Cert 11 1280 58149737003040059690390169 2 174449211009120179071170507 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 (glue t6 (glue t7 t8))))))))
  exact proof

/-- A certificate may be used at an arbitrary parameter and with any
    shortcut-invariant predicate. The slope comparison is essential. -/
theorem carry {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {n x s y t : ℕ} (ok : Cert n x s y t) (u : ℕ) :
    P (x+2^n*(s*u)) ↔ P (y+t*u) := by
  have along (i z : ℕ) : P z ↔ P (shortcutStep^[i] z) := by
    induction i generalizing z with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply]
      exact (inv z).trans (ih _)
  exact (along n _).trans (iff_of_eq (congrArg P (translate ok u)))

/-- Two normalized labels coalesce on a dyadic class. No assumption on
    the parity of either original slope is needed. -/
theorem contact {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {n r a b s t y h : ℕ}
    (left : Cert n (a+s*r) s y h) (right : Cert n (b+t*r) t y h)
    (u : ℕ) : P (a+s*(r+2^n*u)) ↔ P (b+t*(r+2^n*u)) := by
  rw [show a+s*(r+2^n*u)=a+s*r+2^n*(s*u) by ring,
      show b+t*(r+2^n*u)=b+t*r+2^n*(t*u) by ring]
  exact (carry inv left u).trans (carry inv right u).symm

#print axioms carry
#print axioms contact
#print axioms sound
#print axioms translate
#print axioms lowerV
#print axioms upperV
#print axioms lowerW
#print axioms upperW
end CollatzConjecture.Ray40OrbitCheck
