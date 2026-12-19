import Collatz.Ledger.MixedResiduesMore

/-! Six 11-step cofactor returns and three exits (n-2fdc4b9a39).
For the pair (X-41, X-91) with X = r+2048j:
* returns (r,a) ∈ {(0,0),(455,486),(920,981),(1399,1494),(1400,1494),(2047,2187)} give, after
  11 shortcut steps, the same pair shape (X'-41, X'-91) with X' = a+2187j;
* exits r ∈ {643,645,1327} merge the pair after 11 steps.
`Chain k X` is a string of k returns followed by an exit. `merge_of_chain` shows that the
two arms agree at clock 11(k+1). `merged_at_raw` transports this to raw clock 2165+11(k+1),
with the raw-2165 pair of n-ec5be4448b as explicit hypotheses. The class r=0 is written
with representative 2048 (X ≥ 2048), so that X-41 = 2007+2048(j-1) stays in ℕ. -/
namespace CollatzConjecture.CofactorReturnExit

/-- Return residues with their new constants; (2048,2187) is the class (0,0). -/
def rets : List (ℕ×ℕ) := [(2048,2187),(455,486),(920,981),(1399,1494),(1400,1494),(2047,2187)]

theorem rets_data : ∀ p ∈ rets,
    shortcutStep^[11] (p.1-41) = p.2-41 ∧ shortcutSlope 11 (p.1-41) = 2187 ∧
    shortcutStep^[11] (p.1-91) = p.2-91 ∧ shortcutSlope 11 (p.1-91) = 2187 ∧
    91 ≤ p.1 ∧ p.1 ≤ 2048 ∧ 91 ≤ p.2 := by decide +kernel

def exits : List ℕ := [643,645,1327]

theorem exits_data : ∀ r ∈ exits,
    shortcutStep^[11] (r-41) = shortcutStep^[11] (r-91) ∧
    shortcutSlope 11 (r-41) = shortcutSlope 11 (r-91) ∧ 91 ≤ r ∧ r < 2048 := by decide +kernel

/-- k returns followed by an exit, starting from X. -/
inductive Chain : ℕ → ℕ → Prop
  | exit {X r : ℕ} : r ∈ exits → X % 2048 = r → Chain 0 X
  | ret {k X : ℕ} (p : ℕ×ℕ) : p ∈ rets → X % 2048 = p.1 % 2048 → p.1 ≤ X →
      Chain k (p.2+2187*((X-p.1)/2048)) → Chain (k+1) X

theorem ret_step {X : ℕ} {p : ℕ×ℕ} (hp : p ∈ rets) (hm : X % 2048 = p.1 % 2048) (hle : p.1 ≤ X) :
    shortcutStep^[11] (X-41) = (p.2+2187*((X-p.1)/2048))-41 ∧
    shortcutStep^[11] (X-91) = (p.2+2187*((X-p.1)/2048))-91 := by
  obtain ⟨a1,s1,a2,s2,l1,l2,l3⟩ := rets_data p hp
  have split : X = p.1+2^11*((X-p.1)/2048) := by
    have := Nat.div_add_mod (X-p.1) 2048
    have : (X-p.1) % 2048 = 0 := by omega
    rw [show (2:ℕ)^11 = 2048 by norm_num]; omega
  have e1 : X-41 = (p.1-41)+2^11*((X-p.1)/2048) := by omega
  have e2 : X-91 = (p.1-91)+2^11*((X-p.1)/2048) := by omega
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, a1, s1, a2, s2]
  constructor <;> omega

theorem exit_step {X r : ℕ} (hr : r ∈ exits) (hm : X % 2048 = r) :
    shortcutStep^[11] (X-41) = shortcutStep^[11] (X-91) := by
  obtain ⟨a, s, l1, l2⟩ := exits_data r hr
  have split : X = r+2^11*(X/2048) := by
    have := Nat.div_add_mod X 2048
    rw [show (2:ℕ)^11 = 2048 by norm_num]; omega
  have e1 : X-41 = (r-41)+2^11*(X/2048) := by omega
  have e2 : X-91 = (r-91)+2^11*(X/2048) := by omega
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, a, s]

/-- Any finite return string followed by an exit merges the pair at clock 11(k+1). -/
theorem merge_of_chain {k X : ℕ} (c : Chain k X) :
    shortcutStep^[11*(k+1)] (X-41) = shortcutStep^[11*(k+1)] (X-91) := by
  induction c with
  | exit hr hm => exact exit_step hr hm
  | ret p hp hm hle _ ih =>
    obtain ⟨e1, e2⟩ := ret_step hp hm hle
    rw [show 11*(_+1+1) = 11*(_+1)+11 by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, e1, e2]
    exact ih

/-- With the raw-2165 pair as hypotheses, the two B arms merge at raw clock 2165+11(k+1). -/
theorem merged_at_raw {k X lo hi : ℕ} (c : Chain k X)
    (hlo : shortcutStep^[2165] lo = X-41) (hhi : shortcutStep^[2165] hi = X-91) :
    shortcutStep^[2165+11*(k+1)] lo = shortcutStep^[2165+11*(k+1)] hi := by
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_add_apply, hlo, hhi]
  exact merge_of_chain c

#print axioms merge_of_chain
#print axioms merged_at_raw
end CollatzConjecture.CofactorReturnExit
