import Collatz.Community.Ledger.SuffixSafeConeFrontier
import Collatz.Community.Ledger.SuffixSafeConeResidues

namespace CollatzConjecture.SuffixSafeWallet.ConeBatch
open Function ConeSeparation ConeTable ConeGateChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

private def packedDistance : ℕ := 0x6cfb5f6af49f69f98f77f8af45f8af88f78f5af67f67f97f93f45f59f96f37f7af16f78f97f9af45f6cfb5f6af49f69f98f27f83f45f8af88f78f5af67f67f97f98f40f59f16f77f7af66f78f97f93f45f6cfb5f6af49f69f98f77f8af45f8af88f78f5af67f67f27f13f45f59f96f37f7af66f78f97f9af45f6cfb5f6af49f62f98f77f83f45f8af88f70f5af17f67f97f98f45f59f96f77f7af66f78f27f93f45f6cfb5f6af49f69f98f77f8af45f8af18f78f5af67f67f97f93f45f59f96f37f7af66f78f97f9af45f6cfb5f6af49f69f90f27f13f45f8af88f78f5af67f67f97f98f45f59f96f77f7af66f78f97f93f45f6cfb5f6af49f19f98f77f8af45f1af88f78f5af67f67f27f93f45f59f96f37f7af66f78f97f9af40f6cf15f6af49f62f98f77f83f45f8af88f78f5af67f67f97f98f45f59f96f77f7af66f78f27f13f45f6cfb5f6af49f69f98f77f8af45f8af88f78f5af67f67f97f93f45f59f96f30f7af16f78f97f9af45f6cfb5f6af49f69f98f27f83f45f8af88f78f5af67f67f97f98f45f59f16f77f7af66f78f97f93f45f6cfb5f6af49f69f98f77f8af45f8af88f78f5af67f60f27f13f45f59f96f37f7af66f78f97f9af45f6cfb5f6af49f62f98f77f83f45f8af88f78f5af17f67f97f98f45f59f96f77f7af66f78f27f93f45f6cfb5f6af49f69f98f77f8af40f8af18f78f5af67f67f97f93f45f59f96f37f7af66f78f97f9af45f6cfb5f6af49f69f98f27f13f45f8af88f78f5af67f67f97f98f45f59f96f77f7af66f78f97f93f45f6cfb5f60f49f19f98f77f8af45f1af88f78f5af67f67f27f93f45f59f96f37f7af66f78f07f9af45f6cf15f6af49f62f98f77f83f45f8af88f78f5af67f67f97f98f45f59f96f77f7af66f70f27f13f45f
def delta (v : ℕ) := (packedDistance >>> (4*(v%1296)))%16
private theorem distances : (List.range 1296).all (fun r => decide (delta r=ConeResidues.distance r))=true := by decide +kernel
theorem delta_eq (x : ℕ) : delta x=ConeResidues.distance x := by
  have h:=of_decide_eq_true (show decide (delta (x%1296)=ConeResidues.distance (x%1296))=true from
    List.all_eq_true.mp distances _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  simpa [delta,ConeResidues.distance] using h

def scan (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,v =>
    if k+1≤delta v then true else test v (k+1) &&
      (if k=0 then true else scan test k (2*v) &&
        (if v%3=2 ∧ ((2*v-1)/3)%3≠0 then scan test k ((2*v-1)/3) else true))

theorem scan_eq (test : ℕ → ℕ → Bool) (k v : ℕ) : scan test k v=ConeResidues.scan test k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [scan,ConeResidues.scan,delta_eq];simp only [ih]

theorem combine {test : ℕ → ℕ → Bool} {k v : ℕ}
    (here : test v (k+1)=true) (even : scan test k (2*v)=true)
    (odd : v%3=2 ∧ ((2*v-1)/3)%3≠0 → scan test k ((2*v-1)/3)=true) :
    scan test (k+1) v=true := by
  rw [scan]
  split
  · rfl
  · rw [here]
    by_cases p : v%3=2 ∧ ((2*v-1)/3)%3≠0
    · simp [even,p,odd p]
    · simp [even,p]

def gate (eligible : ℕ → Bool) (h : ℕ → ℕ) (cap v k : ℕ) :=
  (if v%144=10 ∧ v<cap then decide (k≤h (9*v-1)) || !eligible v else true) &&
  (if v%1296=89 ∧ (v+1)/9<cap then decide (k≤h ((v+1)/9)) || !eligible ((v+1)/9) else true)

def entry (eligible : ℕ → Bool) (h g : ℕ → ℕ) (cap : ℕ) (heavy : List (ℕ × ℕ)) (v n : ℕ) :=
  decide (n≤h (shortcutStep v)+1) &&
    (if 35<n then decide ((v,n)∈heavy) else scan (gate eligible h cap) (n-1) v) &&
    ConeFrontier.exitTest h g 64 v

theorem facts {eligible : ℕ → Bool} {h g : ℕ → ℕ} {cap : ℕ} {heavy : List (ℕ × ℕ)}
    (valid : ∀ B, TriplingMersenneSupport.S B → eligible B=true)
    (limit : ∀ v, g v≤64)
    (roots : ∀ p∈heavy, scan (gate eligible h cap) (p.2-1) p.1=true)
    (cert : ∀ v, 0<h v → entry eligible h g cap heavy v (h v)=true) :
    (∀ v, h v≤h (shortcutStep v)+1) ∧ GateClosed h cap ∧ (∀ v, 0<h v → ¬Covers g 0 v) := by
  constructor
  · intro v
    by_cases pos : 0<h v
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cert v pos)).1).1
    · omega
  constructor
  · have checks (v : ℕ) (pos : 0<h v) : ConeResidues.scan (gate eligible h cap) (h v-1) v=true := by
      rw [←scan_eq]
      have result:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (cert v pos)).1).2
      by_cases big : 35<h v
      · rw [if_pos big] at result
        exact roots (v,h v) (of_decide_eq_true result)
      · simpa only [if_neg big] using result
    intro B positive sparse price k
    obtain ⟨r,m,t,st,eq,phase,no⟩ := TriplingOneFamilySparseRequests.sparse_iff.mp sparse
    have ok:=valid B sparse
    constructor
    · intro hit
      obtain ⟨q,ge,test⟩:=ConeResidues.test_at checks (by omega : B%3≠0) (ConeResidues.endpoint (Or.inl phase)) hit
      have bound:=(Bool.and_eq_true_iff.mp test).1
      simp [phase,price,ok] at bound
      exact at_label (by omega)
    · intro hit
      have phase' : (9*B-1)%1296=89 := by omega
      obtain ⟨q,ge,test⟩:=ConeResidues.test_at checks (by omega : (9*B-1)%3≠0) (ConeResidues.endpoint (Or.inr phase')) hit
      have bound:=(Bool.and_eq_true_iff.mp test).2
      have quot : (9*B-1+1)/9=B := by omega
      simp [phase',quot,price,ok] at bound
      exact at_label (by omega)
  · exact ConeFrontier.disjoint limit fun v pos => (Bool.and_eq_true_iff.mp (cert v pos)).2

theorem no_cover_of_le {f g : ℕ → ℕ} (le : ∀ v, f v≤g v) {x : ℕ} (miss : ¬Covers g 0 x) : ¬Covers f 0 x := by
  rintro ⟨j,h⟩
  exact miss ⟨j,lt_of_lt_of_le h (le _)⟩

end CollatzConjecture.SuffixSafeWallet.ConeBatch
