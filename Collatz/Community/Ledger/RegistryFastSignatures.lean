import Collatz.Community.Ledger.RegistrySignatureAPI

/-! A dyadic-factor witness makes the exact mathematical valuation executable in
bounded registry checks. The factorization and odd-cofactor equations are both checked. -/
namespace CollatzConjecture.RegistryFastSignatures
open RegistrySignatureAPI RegistryWeightTable TriplingOneFamilySparseRequests TriplingMersenneSupport

def fastA (r : RequestRay) := (r.sourceStride.gcd (2^64)).log2

def witness (r : RequestRay) : Bool :=
  let a:=fastA r
  let u:=r.sourceStride / 2^a
  decide (r.sourceStride=2^a*u ∧ u%2=1)

private theorem factor_exp {s a u : ℕ} (shape : s=2^a*u) (odd : u%2=1) :
    s.factorization 2=a := by
  have un : u≠0 := by omega
  have nd : ¬2 ∣ u := by omega
  rw [shape,Nat.factorization_mul (by positivity) un,Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd nd,Nat.add_zero]

theorem exactA {r : RequestRay} (h : witness r=true) : dyadic r=fastA r := by
  let u := r.sourceStride/2^(fastA r)
  have eqn : r.sourceStride=2^(fastA r)*u ∧ u%2=1 := of_decide_eq_true h
  exact factor_exp eqn.1 eqn.2

def accepted (r : RequestRay) (a : ℕ) := (List.range (a+1)).all fun i =>
  decide (99*2^i≤100*3^(shortcutOddCount i r.sourceBase))

def tagged (r : RequestRay) : Option ℕ :=
  let a:=fastA r
  if accepted r a then some (pack a (bandLog r) (shortcutOddCount a r.sourceBase)) else none

def bounded (r : RequestRay) :=
  let a:=fastA r
  decide (0<r.sourceStride ∧ 615≤r.sourceBase ∧ a≤r.sourceBase.log2+1 ∧
    2^(bandLog r)≤r.parentStride ∧ bandLog r≤48 ∧ a<64 ∧
    2^a*r.parentBase≤2^(bandLog r)*r.sourceBase ∧
    2^a*r.parentStride≤2^(bandLog r)*r.sourceStride)

theorem tag_eq {r : RequestRay} (h : witness r=true) : tag r=tagged r := by
  unfold tag tagged accepts accepted oddCount
  rw [exactA h]

theorem valid_eq {r : RequestRay} (h : witness r=true) : valid r=bounded r := by
  unfold valid bounded
  rw [exactA h]

theorem initial_witness : witness mersenneRay=true := by decide +kernel
theorem initial_valid : valid mersenneRay=true := by
  rw [valid_eq initial_witness]
  decide +kernel

theorem initial_tag : tag mersenneRay=some (pack 8 16 8) := by
  rw [tag_eq initial_witness]
  decide +kernel

end CollatzConjecture.RegistryFastSignatures
