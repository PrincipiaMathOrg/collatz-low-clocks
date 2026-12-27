import Collatz.Community.Ledger.OneFamilySparseMaximumSmallerSender
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse18808Volunteer
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private result replay from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

structure Entry where
  residue : ℕ
  bits : ℕ
  trits : ℕ
  upper : Bool
  sender : ℕ
  senderStride : ℕ
  sourceClock : ℕ
  senderClock : ℕ
  meeting : ℕ
  meetingStride : ℕ

def modulus (g : Entry) := 2^g.bits*3^g.trits
def origin (g : Entry) := 1086666715+8589934592*g.residue
def stride (g : Entry) := 8589934592*modulus g
def issuer (g : Entry) := 1661904667+1289945088*origin g
def port (g : Entry) := if g.upper then 31944599201+24794911296*origin g else issuer g
def portStride (g : Entry) := (if g.upper then 24794911296 else 1289945088)*stride g
def buyer (g : Entry) := 326743752981898+253613523861504*origin g
def period (g : Entry) := 253613523861504*stride g

def good (g : Entry) : Bool := decide (
  g.residue < modulus g ∧ 0 < g.sender ∧ g.sender < issuer g ∧
  g.senderStride ≤ 1289945088*stride g ∧
  replay g.sourceClock (port g) (portStride g) = some (g.meeting,g.meetingStride) ∧
  replay g.senderClock g.sender g.senderStride = some (g.meeting,g.meetingStride))

theorem original (g : Entry) (ok : good g=true) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer g+period g*j)) :
    Q P (buyer g+period g*j) := by
  obtain ⟨_,pos,small,slope,left,right⟩ := of_decide_eq_true ok
  let u := origin g+stride g*j
  have addr : buyer g+period g*j = 326743752981898+253613523861504*u := by
    dsimp [buyer,period,u]; ring
  have yaddr : 1661904667+1289945088*u = issuer g+(1289945088*stride g)*j := by
    dsimp [issuer,u]; ring
  have zaddr : 31944599201+24794911296*u =
      (31944599201+24794911296*origin g)+(24794911296*stride g)*j := by dsimp [u]; ring
  rw [addr] at below ⊢
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller u
    (g.sender+g.senderStride*j) g.sourceClock g.senderClock inv below (by omega)
  · rw [yaddr]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right j slope)
  · have hit := (result _ _ _ _ _ j left).trans (result _ _ _ _ _ j right).symm
    cases e : g.upper with
    | false =>
      left
      rw [yaddr]
      simpa [port,portStride,e] using hit
    | true =>
      right
      rw [zaddr]
      simpa [port,portStride,e] using hit

theorem selected_original (g : Entry) (ok : good g=true) (b : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b (buyer g) (period g))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  have size : period g = 2^(65+g.bits)*3^(10+g.trits) := by
    unfold period stride modulus
    rw [pow_add 2 65, pow_add 3 10]
    ring
  rw [size] at hit
  obtain ⟨j,hj⟩ := (HeightOneSparseJacobiOriginal.actual_membership b (buyer g) _ _).mp hit
  rw [←size] at hj
  rw [hj] at below ⊢
  exact original g ok j inv below

#print axioms original
#print axioms selected_original
end CollatzConjecture.OneFamilySparse18808Volunteer
