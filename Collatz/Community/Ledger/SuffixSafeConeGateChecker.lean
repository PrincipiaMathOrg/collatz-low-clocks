import Collatz.Community.Ledger.SuffixSafeConeSeparation

/-! A finite chart proves closure of its implicit ordinary balls at gate darts.
Each chart entry checks its inverse tree. A descendant's own sufficient label
cuts off that branch, because a shortest witnessing forward prefix never
passes an earlier sufficient label. -/
namespace CollatzConjecture.SuffixSafeWallet.ConeGateChecker
open Function ConeSeparation

def branch (label : ℕ → ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,v =>
    let twice:=2*v
    let odd:=(2*v-1)/3
    test v (k+1) &&
      (decide (k+1 ≤ label twice) || branch label test k twice) &&
      (if v%3=2 ∧ odd%3≠0 then decide (k+1 ≤ label odd) || branch label test k odd else true)

private theorem forward_unit {n : ℕ} (unit : n%3≠0) : shortcutStep n%3≠0 := by
  by_cases e : Even n
  · rw [shortcutStep,if_pos e]
    have h:=Nat.even_iff.mp e
    omega
  · rw [shortcutStep,if_neg e]
    have h : n%2≠0 := by simpa only [Nat.even_iff] using e
    omega

private theorem iter_unit {n : ℕ} (unit : n%3≠0) (i : ℕ) : (shortcutStep^[i] n)%3≠0 := by
  induction i with
  | zero => exact unit
  | succ i ih => rw [iterate_succ_apply'];exact forward_unit ih

private theorem predecessor {n v : ℕ} (step : shortcutStep n=v) :
    n=2*v ∨ (v%3=2 ∧ n=(2*v-1)/3) := by
  by_cases e : Even n
  · rw [shortcutStep,if_pos e] at step
    have h:=Nat.even_iff.mp e
    exact Or.inl (by omega)
  · rw [shortcutStep,if_neg e] at step
    have h : n%2≠0 := by simpa only [Nat.even_iff] using e
    exact Or.inr (by constructor <;> omega)

private theorem child {h : ℕ → ℕ} {test : ℕ → ℕ → Bool} {k n v : ℕ}
    (checked : branch h test (k+1) v=true) (next : shortcutStep n=v)
    (unit : n%3≠0) (smaller : h n<k+1) : branch h test k n=true := by
  have parts := Bool.and_eq_true_iff.mp checked
  rcases predecessor next with eq|⟨mod,eq⟩
  · have b := (Bool.and_eq_true_iff.mp parts.1).2
    rw [←eq] at b
    simpa [Nat.not_le_of_lt smaller] using b
  · have b := parts.2
    simp only [←eq,mod,unit,and_self,if_true] at b
    simpa [Nat.not_le_of_lt smaller,unit] using b

private theorem find_test {h : ℕ → ℕ} {test : ℕ → ℕ → Bool} {x k : ℕ}
    (pos : 0<k) (unit : x%3≠0) (j K : ℕ) (size : k+j≤K)
    (first : ∀ i<j, h (shortcutStep^[i] x)≤k+i)
    (checked : branch h test K (shortcutStep^[j] x)=true) :
    ∃ q, k≤q ∧ test x q=true := by
  induction j generalizing K with
  | zero =>
    cases K with
    | zero => omega
    | succ t => exact ⟨t+1,by omega,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1⟩
  | succ j ih =>
    cases K with
    | zero => omega
    | succ t =>
      have bound:=first j (Nat.lt_succ_self j)
      have below := child checked (show shortcutStep (shortcutStep^[j] x)=shortcutStep^[j+1] x from
        (iterate_succ_apply' ..).symm) (iter_unit unit j) (by omega)
      exact ih t (by omega) (fun i hi => first i (Nat.lt_succ_of_lt hi)) below

theorem test_at_cover {label : ℕ → ℕ} {test : ℕ → ℕ → Bool} {k x : ℕ}
    (entries : ∀ v, 0<label v → branch label test (label v-1) v=true)
    (unit : x%3≠0) (hit : Covers label (k+1) x) :
    ∃ q, k+1≤q ∧ test x q=true := by
  classical
  let P := fun j => k+1+j<label (shortcutStep^[j] x)
  have ex : ∃ j, P j := hit
  let j := Nat.find ex
  have last : P j := Nat.find_spec ex
  change k+1+j<label (shortcutStep^[j] x) at last
  apply find_test (h:=label) (k:=k+1) (by omega) unit j (label (shortcutStep^[j] x)-1) (by omega)
  · intro i hi
    have no := Nat.find_min ex hi
    change ¬ k+1+i<label (shortcutStep^[i] x) at no
    omega
  · exact entries _ (by omega)

def gateTest (label : ℕ → ℕ) (allow : ℕ → Bool) (v budget : ℕ) : Bool :=
  (if allow v then decide (budget≤label (9*v-1)) else true) &&
  (if (v+1)%9=0 ∧ allow ((v+1)/9)=true then decide (budget≤label ((v+1)/9)) else true)

theorem closes {h : ℕ → ℕ} {allow : ℕ → Bool} {limit : ℕ}
    (relax : ∀ B, 0<B → TriplingMersenneSupport.S B → B<limit → allow B=true ∧ B%3=1)
    (entries : ∀ v, 0<h v → branch h (gateTest h allow) (h v-1) v=true) :
    GateClosed h limit := by
  intro B pos sparse price k
  obtain ⟨ok,mod⟩ := relax B pos sparse price
  constructor
  · intro hit
    obtain ⟨q,ge,test⟩ := test_at_cover entries (by omega : B%3≠0) hit
    have bound := (Bool.and_eq_true_iff.mp test).1
    simp only [ok,if_true,decide_eq_true_eq] at bound
    exact at_label (by omega)
  · intro hit
    obtain ⟨q,ge,test⟩ := test_at_cover entries (by omega : (9*B-1)%3≠0) hit
    have bound := (Bool.and_eq_true_iff.mp test).2
    have quot : (9*B-1+1)/9=B := by omega
    have rem : (9*B-1+1)%9=0 := by omega
    simp only [quot,rem,ok,and_self,if_true,decide_eq_true_eq] at bound
    exact at_label (by omega)

end CollatzConjecture.SuffixSafeWallet.ConeGateChecker
