import Collatz.Community.Ledger.OneFamilySparse11975SectionCensus

namespace CollatzConjecture.OneFamilySparse11975Whole
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse11975Section OneFamilySparseDeadCylinder
open private outside along from Collatz.Community.Ledger.OneFamilySparseSingleSurvivor
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

open private resolve_cofactor from Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

private def aux : RequestRay := ⟨2007909375,8153726976,926289380746,3761479876608⟩
private theorem whole (k n r : ℕ)
    (inverse : (91*aux.parentStride)%301989888=2359296%301989888)
    (check : (parent aux r)%301989888=rawBuyer n%301989888) (least : r<128)
    (size : 32≤Nat.size (issuer r))
    (co : contracts (issuer r) 1043677052928 32 (issuer r) 1043677052928=true)
    {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    (below : TriplingAgreementBelowWith V P (rawBuyer (n+128*k))) : Q P (rawBuyer (n+128*k)) := by
  apply outside (by dsimp [rawBuyer];omega) inv below
  intro live
  obtain ⟨j,same,guard⟩ := retained_iff_owner OneFamilySparse11975SectionCensus.catalogue _ live
  have filed : parent aux j=rawBuyer n+301989888*k := by
    change actual j=_
    rw [←same]
    dsimp [rawBuyer]
    omega
  obtain ⟨p,he⟩ := resolve_cofactor (r:=aux) (g:=2359296) (m:=128) (v:=91)
      filed (by decide) (by decide) inverse check least
  have sameN : issuer j=issuer r+1043677052928*p := by rw [he];dsimp [issuer];omega
  rw [sameN] at guard
  have dd := drops_mono (issuer r+1043677052928*p) (Nat.size (issuer r+1043677052928*p)) 32 (issuer r+1043677052928*p)
      (size.trans (Nat.size_le_size (Nat.le_add_right _ _)))
      (contracts_sound _ _ 32 _ _ co p)
  exact Bool.noConfusion (dd.symm.trans guard)

theorem raw1828760 (k : ℕ) {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    (below : TriplingAgreementBelowWith V P (10+144*(1828760+2097152*k))) :
    Q P (10+144*(1828760+2097152*k)) := by
  have eqn : 10+144*(1828760+2097152*k)=rawBuyer (111+128*k) := by dsimp [rawBuyer];omega
  rw [eqn] at below ⊢
  exact whole k 111 41 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) inv below

theorem raw976792 (k : ℕ) {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    (below : TriplingAgreementBelowWith V P (10+144*(976792+2097152*k))) :
    Q P (10+144*(976792+2097152*k)) := by
  have eqn : 10+144*(976792+2097152*k)=rawBuyer (59+128*k) := by dsimp [rawBuyer];omega
  rw [eqn] at below ⊢
  exact whole k 59 45 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) inv below

theorem raw1370008 (k : ℕ) {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    (below : TriplingAgreementBelowWith V P (10+144*(1370008+2097152*k))) :
    Q P (10+144*(1370008+2097152*k)) := by
  have eqn : 10+144*(1370008+2097152*k)=rawBuyer (83+128*k) := by dsimp [rawBuyer];omega
  rw [eqn] at below ⊢
  exact whole k 83 53 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) inv below

theorem raw2090904 (k : ℕ) {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    (below : TriplingAgreementBelowWith V P (10+144*(2090904+2097152*k))) :
    Q P (10+144*(2090904+2097152*k)) := by
  have eqn : 10+144*(2090904+2097152*k)=rawBuyer (127+128*k) := by dsimp [rawBuyer];omega
  rw [eqn] at below ⊢
  exact whole k 127 89 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) inv below

theorem raw1238936 (k : ℕ) {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    (below : TriplingAgreementBelowWith V P (10+144*(1238936+2097152*k))) :
    Q P (10+144*(1238936+2097152*k)) := by
  have eqn : 10+144*(1238936+2097152*k)=rawBuyer (75+128*k) := by dsimp [rawBuyer];omega
  rw [eqn] at below ⊢
  exact whole k 75 93 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) inv below

theorem raw2156440 (k : ℕ) {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m)) :
    Q P (10+144*(2156440+16777216*k)) := by
  have l := row 310527370 2415919104 28 614774 4782969 k (by decide) (by decide +kernel)
  have u := row 2794746329 21743271936 28 614774 4782969 k (by decide) (by decide +kernel)
  have a : 10+144*(2156440+16777216*k)=310527370+2415919104*k := by omega
  have b : 9*(10+144*(2156440+16777216*k))-1=2794746329+21743271936*k := by omega
  change P (10+144*(2156440+16777216*k)) ↔ P (9*(10+144*(2156440+16777216*k))-1)
  rw [a] at b ⊢
  rw [b]
  exact (along inv 28 _).trans ((Iff.of_eq (congrArg P (l.trans u.symm))).trans (along inv 28 _).symm)

#print axioms raw1828760
#print axioms raw976792
#print axioms raw1370008
#print axioms raw2090904
#print axioms raw1238936
#print axioms raw2156440
end CollatzConjecture.OneFamilySparse11975Whole
