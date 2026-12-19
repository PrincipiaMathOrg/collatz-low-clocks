import Collatz.Community.Ledger.RivalResidues

/-! Unrestricted binary exceptions at clocks 34, 35 and 68.
Only 1, 13 and 3 residues respectively require any further work. -/
namespace CollatzConjecture.RivalResidues
open Function CommonContinuation ExactArrival TwoNeighborWinners OptimalEndpoint
open LiftedRivalWitness BinaryRivalCertificate PairedTerminalWindow
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
noncomputable section

def roots35 : List ℕ := [1483832315,1836153851,9757720571,14368734203,19203316731,
  19985693691,22290300923,22642622459,25476881403,27605957627,27701959675,
  29961116667,32446808059]

def roots68 : List ℕ := [903353899148571879,153340305680989877479,166399069120737244391]

theorem no_hint {n h i x a j z k : ℕ} (hs : Secure n h) (hi : i ≤ h) (ha : a ≤ i)
    (h0 : run i (n%2^i) = (x,3^a)) (hp : proofAt i x a j z k = true) : False := by
  rw [run_eq,Prod.mk.injEq] at h0
  have ht : n%2^i+2^i*(n/2^i) = n := Nat.mod_add_div _ _
  have hy : Path n i x a (n/2^i) := by
    refine ⟨ha,?_,?_⟩
    · rw [slope_count,odds_residue _ _ _ le_rfl,← slope_count,h0.2]
    · calc
        _ = shortcutStep^[i] (n%2^i+2^i*(n/2^i)) := by rw [ht]
        _ = _ := by rw [shortcutIterate_add_pow,h0.1,h0.2]
  exact blocks hs hi hy hp

theorem only34 {n m j : ℕ} (hn : 2^20≤n) (hm : n < m)
    (he : shortcutStep^[34] n = shortcutStep^[j] m) (hw : Wins m j) :
    n%2^34=1836153851 := by
  apply of_decide_eq_true
  apply exceptions (exc:=fun z => decide (z=1836153851)) hn (by decide) (by decide) hm he hw
  intro d hd
  unfold Neighbor at hd
  rcases (show d=4 ∨ d=8 ∨ d=12 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem only35 {n m j : ℕ} (hn : 2^20≤n) (hm : n < m)
    (he : shortcutStep^[35] n = shortcutStep^[j] m) (hw : Wins m j) :
    n%2^35 ∈ roots35 := by
  have har : n%2^35=686906363 ∨ n%2^35=22371466235 ∨ n%2^35 ∈ roots35 := by
    apply of_decide_eq_true
    apply exceptions (exc:=fun z => decide (z=686906363 ∨ z=22371466235 ∨ z ∈ roots35))
      hn (by decide) (by decide) hm he hw
    intro d hd
    unfold Neighbor at hd
    rcases (show d=4 ∨ d=8 ∨ d=12 by omega) with rfl|rfl|rfl <;> decide +kernel
  have hs := safe (h:=35) hn (by decide) hm.le he hw
  rcases har with ha|ha|ha
  · have hv : n%2^20=89083 := by
      rw [← Nat.mod_mod_of_dvd n (show (2:ℕ)^20 ∣ 2^35 by decide),ha]
      decide
    exact (no_hint (i:=20) (x:=135452) (a:=13) (j:=4) (z:=80267) (k:=3)
      hs (by decide) (by decide) (by rw [hv]; decide +kernel) (by decide +kernel)).elim
  · have hv : n%2^31=896629755 := by
      rw [← Nat.mod_mod_of_dvd n (show (2:ℕ)^31 ∣ 2^35 by decide),ha]
      decide
    exact (no_hint (i:=31) (x:=1455822335) (a:=20) (j:=4) (z:=862709531) (k:=3)
      hs (by decide) (by decide) (by rw [hv]; decide +kernel) (by decide +kernel)).elim
  · exact ha

theorem only68 {n m j : ℕ} (hn : 2^20≤n) (hr : n%9≠3 ∧ n%9≠6) (hm : n < m)
    (he : shortcutStep^[68] n = shortcutStep^[j] m) (hw : Wins m j) :
    n%2^68 ∈ roots68 := by
  apply of_decide_eq_true
  apply exceptions (exc:=fun z => decide (z ∈ roots68)) hn (by decide) (by decide) hm he hw
  intro d hd
  unfold Neighbor at hd
  rcases (show d=8 ∨ d=12 by omega) with rfl|rfl <;> decide +kernel

#print axioms only34
#print axioms only35
#print axioms only68
end
end CollatzConjecture.RivalResidues
