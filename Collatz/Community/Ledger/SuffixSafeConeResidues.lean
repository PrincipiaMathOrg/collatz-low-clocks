import Collatz.Community.Ledger.SuffixSafeConeGateChecker

/-! A finite ordinary-step quotient supplies a lower bound for the number of
forward steps since any possible wallet gate endpoint. A backward tree of
smaller depth therefore needs no gate tests. -/
namespace CollatzConjecture.SuffixSafeWallet.ConeResidues
open Function ConeSeparation ConeGateChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def packed : Array ℕ := #[0xf66f70f27f13f45f,0x8f45f59f96f77f7a,0x78f5af67f67f97f9,0xf77f83f45f8af88f,0xcf15f6af49f62f98,0x66f78f07f9af45f6,0xf45f59f96f37f7af,0x8f5af67f67f27f93,0x77f8af45f1af88f7,0xfb5f60f49f19f98f,0x6f78f97f93f45f6c,0x45f59f96f77f7af6,0xf5af67f67f97f98f,0x7f13f45f8af88f78,0xb5f6af49f69f98f2,0xf78f97f9af45f6cf,0x5f59f96f37f7af66,0x5af67f67f97f93f4,0xf8af40f8af18f78f,0x5f6af49f69f98f77,0x78f27f93f45f6cfb,0xf59f96f77f7af66f,0xaf17f67f97f98f45,0x83f45f8af88f78f5,0xf6af49f62f98f77f,0x8f97f9af45f6cfb5,0x59f96f37f7af66f7,0xf67f60f27f13f45f,0xaf45f8af88f78f5a,0x6af49f69f98f77f8,0xf97f93f45f6cfb5f,0x9f16f77f7af66f78,0x67f67f97f98f45f5,0xf45f8af88f78f5af,0xaf49f69f98f27f83,0x97f9af45f6cfb5f6,0xf96f30f7af16f78f,0x7f67f97f93f45f59,0x45f8af88f78f5af6,0xf49f69f98f77f8af,0x7f13f45f6cfb5f6a,0x96f77f7af66f78f2,0xf67f97f98f45f59f,0x5f8af88f78f5af67,0x49f62f98f77f83f4,0xf9af40f6cf15f6af,0x6f37f7af66f78f97,0x67f27f93f45f59f9,0xf1af88f78f5af67f,0x9f19f98f77f8af45,0x93f45f6cfb5f6af4,0xf77f7af66f78f97f,0x7f97f98f45f59f96,0x8af88f78f5af67f6,0xf69f90f27f13f45f,0xaf45f6cfb5f6af49,0x37f7af66f78f97f9,0xf97f93f45f59f96f,0xaf18f78f5af67f67,0x69f98f77f8af45f8,0xf45f6cfb5f6af49f,0x7f7af66f78f27f93,0x97f98f45f59f96f7,0xf88f70f5af17f67f,0x2f98f77f83f45f8a,0x45f6cfb5f6af49f6,0xf7af66f78f97f9af,0x7f13f45f59f96f37,0x88f78f5af67f67f2,0xf98f77f8af45f8af,0x5f6cfb5f6af49f69,0x7af66f78f97f93f4,0xf98f40f59f16f77f,0x8f78f5af67f67f97,0x98f27f83f45f8af8,0xf6cfb5f6af49f69f,0xaf16f78f97f9af45,0x93f45f59f96f37f7,0xf78f5af67f67f97f,0x8f77f8af45f8af88,0x6cfb5f6af49f69f9]
def distance (x : ℕ) :=
  let residue:=x%1296
  (packed[residue/16]! / 2^(4*(residue%16)))%16

def step (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2

private theorem step_eq (x : ℕ) : step x=shortcutStep x := by
  simp [step,shortcutStep,Nat.even_iff]

private theorem step_mod (x : ℕ) : step x%1296=step (x%2592)%1296 := by
  unfold step
  have h : x%2592%2=x%2 := by omega
  rw [h]
  split <;> omega

private def valid (x : ℕ) := decide (distance (step x)≤distance x+1)
private theorem finite_valid : (List.range 2592).all valid=true := by decide +kernel

theorem forward (x : ℕ) : distance (shortcutStep x)≤distance x+1 := by
  have good:=of_decide_eq_true (show decide (distance (step (x%2592))≤distance (x%2592)+1)=true from
    List.all_eq_true.mp finite_valid _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  rw [←step_eq]
  unfold distance at *
  rw [step_mod]
  have mod : x%2592%1296=x%1296 := by omega
  simpa only [mod] using good

private def gateResidue (r : ℕ) := decide ((r%144=10 ∨ r=89) → distance r=0)
private theorem finite_gate : (List.range 1296).all gateResidue=true := by decide +kernel

theorem endpoint {v : ℕ} (phase : v%144=10 ∨ v%1296=89) : distance v=0 := by
  have check:=of_decide_eq_true (show decide (((v%1296)%144=10 ∨ v%1296=89) → distance (v%1296)=0)=true from
    List.all_eq_true.mp finite_gate _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  have eq : (v%1296)%144=v%144 := by omega
  rw [eq] at check
  simpa [distance] using check phase

private theorem iter_dist {x : ℕ} (zero : distance x=0) (j : ℕ) :
    distance (shortcutStep^[j] x)≤j := by
  induction j with
  | zero => simpa using Nat.le_of_eq zero
  | succ j ih =>
    rw [iterate_succ_apply']
    have h:=forward (shortcutStep^[j] x)
    omega

def scan (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,v =>
    if k+1≤distance v then true else
    test v (k+1) &&
      (if k=0 then true else scan test k (2*v) &&
        (if v%3=2 ∧ ((2*v-1)/3)%3≠0 then scan test k ((2*v-1)/3) else true))

private theorem unit_step {x : ℕ} (ok : x%3≠0) : shortcutStep x%3≠0 := by
  rw [←step_eq]
  unfold step
  split <;> omega

private theorem unit_iter {x : ℕ} (ok : x%3≠0) (j : ℕ) : (shortcutStep^[j] x)%3≠0 := by
  induction j with
  | zero => exact ok
  | succ j ih => rw [iterate_succ_apply'];exact unit_step ih

private theorem pre {x y : ℕ} (equal : shortcutStep x=y) :
    x=2*y ∨ (y%3=2 ∧ x=(2*y-1)/3) := by
  rw [←step_eq] at equal
  unfold step at equal
  split at equal
  · exact Or.inl (by omega)
  · exact Or.inr (by constructor <;> omega)

private theorem reach {test : ℕ → ℕ → Bool} {x k : ℕ} (pos : 0<k)
    (unit : x%3≠0) (zero : distance x=0) (j K : ℕ) (room : k+j≤K)
    (checked : scan test K (shortcutStep^[j] x)=true) : ∃ q, k≤q ∧ test x q=true := by
  induction j generalizing K with
  | zero =>
    cases K with
    | zero => omega
    | succ K =>
      change scan test (K+1) x=true at checked
      have nz : ¬ K+1≤distance x := by omega
      rw [scan,if_neg nz] at checked
      exact ⟨K+1,by omega,(Bool.and_eq_true_iff.mp checked).1⟩
  | succ j ih =>
    cases K with
    | zero => omega
    | succ K =>
      have bound:=iter_dist zero (j+1)
      have nz : ¬K+1≤distance (shortcutStep^[j+1] x) := by omega
      have nk : K≠0 := by omega
      rw [scan,if_neg nz] at checked
      have tail:=(Bool.and_eq_true_iff.mp checked).2
      rw [if_neg nk] at tail
      have children:=Bool.and_eq_true_iff.mp tail
      have eq : shortcutStep (shortcutStep^[j] x)=shortcutStep^[j+1] x := (iterate_succ_apply' ..).symm
      apply ih K (by omega)
      rcases pre eq with h|⟨phase,h⟩
      · simpa only [←h] using children.1
      · have good:=unit_iter unit j
        have con : (shortcutStep^[j+1] x)%3=2 ∧ ((2*(shortcutStep^[j+1] x)-1)/3)%3≠0 := ⟨phase, by rw [←h];exact good⟩
        have result:=children.2
        rw [if_pos con,←h] at result
        exact result

theorem test_at {h : ℕ → ℕ} {test : ℕ → ℕ → Bool} {k x : ℕ}
    (checks : ∀ v, 0<h v → scan test (h v-1) v=true)
    (unit : x%3≠0) (zero : distance x=0) (hit : Covers h (k+1) x) :
    ∃ q, k+1≤q ∧ test x q=true := by
  obtain ⟨j,hj⟩:=hit
  exact reach (by omega) unit zero j (h (shortcutStep^[j] x)-1) (by omega) (checks _ (by omega))

theorem closed {h : ℕ → ℕ} {allow : ℕ → Bool} {limit : ℕ}
    (relax : ∀ B, 0<B → TriplingMersenneSupport.S B → B<limit → allow B=true ∧ B%144=10)
    (checks : ∀ v, 0<h v → scan (gateTest h allow) (h v-1) v=true) : GateClosed h limit := by
  intro B positive sparse price k
  obtain ⟨ok,phase⟩:=relax B positive sparse price
  constructor
  · intro hit
    obtain ⟨q,ge,good⟩:=test_at checks (by omega : B%3≠0) (endpoint (Or.inl phase)) hit
    have lim:=(Bool.and_eq_true_iff.mp good).1
    simp only [ok,if_true,decide_eq_true_eq] at lim
    exact at_label (by omega)
  · intro hit
    have phase' : (9*B-1)%1296=89 := by omega
    obtain ⟨q,ge,good⟩:=test_at checks (by omega : (9*B-1)%3≠0) (endpoint (Or.inr phase')) hit
    have lim:=(Bool.and_eq_true_iff.mp good).2
    have quot : (9*B-1+1)/9=B := by omega
    have rem : (9*B-1+1)%9=0 := by omega
    simp only [quot,rem,ok,and_self,if_true,decide_eq_true_eq] at lim
    exact at_label (by omega)

end CollatzConjecture.SuffixSafeWallet.ConeResidues
