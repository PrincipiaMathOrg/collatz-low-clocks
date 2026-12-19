import Collatz.Community.Ledger.SparseReverseClock
import Collatz.Community.Ledger.FitsCylinderSparse
import Collatz.Community.Ledger.OneFamilyStepBridge

/-!
# Transfer a synchronized merger after the initial rise to every ternary address

For any depth and any binary cylinder proving the affine identity, give a
progression of actual Fits buyers at the original strict rank. The two
clocks from the actual starts differ by 23. See n-609673f8bf and n-9129076e0b.
-/
namespace CollatzConjecture.SparseRiseTransfer

open Function SparseReverseBlocks
open SparseReversePaid (Paid)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (label_iterate)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

def Merge (t R : ℕ) : Prop :=
  ∀ z : ℕ, z % 2^t = R →
    shortcutStep^[t] (z-1) = shortcutStep^[t] (3^21*z-1)

theorem release (k : ℕ) :
    shortcutStep^[2] (9*buyer k-1) = 4*tower k-1 := by
  have o : ¬ Even (9*buyer k-1) := by rw [Nat.even_iff]; unfold buyer; omega
  have a : shortcutStep (9*buyer k-1) = 134+1944*k := by
    rw [shortcutStep, ite_eq_right o]; unfold buyer; omega
  have b : Even (134+1944*k) := by rw [Nat.even_iff]; omega
  change shortcutStep (shortcutStep (9*buyer k-1)) = _
  rw [a,shortcutStep,ite_eq_left b]; unfold tower; omega

theorem transfer {t R N k w : ℕ} (cert : Merge t R) (fit : Fits N k)
    (eq : tower k = width N*w) (res : 3^(4*N+81)*w % 2^t = R) :
    S (buyer k) ∧ Paid (buyer k) := by
  have mem : S (buyer k) :=
    (FitsCylinderSparse.oorWitness_S (FitsCylinderSparse.fits_oorWitness (N:=N) (k:=k) fit)).2
  refine ⟨mem,?_⟩
  intro P inv below
  have wp : 0<w := by
    by_contra! z
    rw [show w=0 by omega,mul_zero] at eq
    unfold tower at eq; omega
  let r := 4*N+81
  let y := 2^r*w-1
  have yp : 0<y := by
    have rp : 0<r := by unfold r; omega
    have big : 1 < 2^r*w :=
      (Nat.one_lt_pow rp.ne' (by decide : 1 < (2:ℕ))).trans_le (Nat.le_mul_of_pos_right _ wp)
    unfold y; omega
  have xeq : 4*tower k = 2^21*(2^r*w) := by
    rw [eq]; unfold width r
    rw [show 4*N+100 = 4*N+81+19 by omega, pow_add]; ring
  have fee : 196609*y ≤ buyer k := by
    unfold y buyer; unfold tower at xeq; omega
  have hit : shortcutStep^[t+r] y =
      shortcutStep^[t+((21+r)+2)] (9*buyer k-1) := by
    conv_rhs =>
      rw [iterate_add_apply,iterate_add_apply,release,xeq,← mul_assoc (2^21) (2^r) w,← pow_add,
        (Row314HeavyEscape.ascent (21+r) w wp).1, pow_add 3 21 r, mul_assoc (3^21) (3^r) w]
    unfold y
    rw [iterate_add_apply,(Row314HeavyEscape.ascent r w wp).1]
    exact cert _ res
  obtain ⟨pos,price⟩ := SparseReverseClock.low fit
  have hi := label_iterate inv (t+r) y
  rw [hit] at hi
  have small : ∀ {v : ℕ}, 0<v → 196609*v≤buyer k → (P v ↔ P 1) :=
    fun {_} => OneFamilyStepBridge.labels_of_sparse_below inv mem below
  exact (label_iterate inv 81 (buyer k)).trans ((small pos price.le).trans
    ((small yp fee).symm.trans (hi.trans (label_iterate inv _ (9*buyer k-1)).symm)))

private theorem select {n a b R : ℕ} (hn : 0<n) (hr : R<n) (cop : Nat.Coprime n b) :
    ∃ i<n, (a+b*i)%n=R := by
  let f : Fin n → Fin n := fun i => ⟨(a+b*i.val)%n,Nat.mod_lt _ hn⟩
  have inj : Injective f := by
    intro x y h
    have hxy : a+b*x.val ≡ a+b*y.val [MOD n] := congrArg Fin.val h
    have e : x.val ≡ y.val [MOD n] :=
      Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' a hxy)
    change x.val%n=y.val%n at e
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at e
    exact Fin.ext e
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨R,hr⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

/-- At each ternary address the whole displayed arithmetic progression is paid.
The number of terms is at least floor(3^(N-m)/2^t). -/
theorem every_address {t R N m a : ℕ} (cert : Merge t R) (hr : R<2^t)
    (small : a<3^m) (room : m≤N) :
    ∃ s : ℕ, ∀ j<3^(N-m)/2^t,
      let k := a+3^m*(s+width N*(2^t*j))
      Fits N k ∧ S (buyer k) ∧ Paid (buyer k) := by
  obtain ⟨b,hb⟩ := impose small room
  have h0 := hb 0 (by positivity)
  simp only [mul_zero,add_zero] at h0
  obtain ⟨w,hw⟩ := h0.1
  let r := 4*N+81
  have cop : Nat.Coprime (2^t) (3^(r+(m+5))) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨i,hi,sel⟩ := select (a:=3^r*w) (Nat.two_pow_pos _) hr cop
  refine ⟨b+width N*i,?_⟩
  intro j hj
  have lt : i+2^t*j < 3^(N-m) := by
    have h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mp
      (show j+1 ≤ 3^(N-m)/2^t from hj)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j] at h; omega
  let u := i+2^t*j
  let k := a+3^m*(b+width N*u)
  have hf : Fits N k := hb u lt
  have form : tower k = width N*(w+3^(m+5)*u) := by
    unfold tower at hw
    unfold tower k
    rw [pow_add 3 m 5]
    calc
      _ = (17+243*(a+3^m*b))+width N*(3^m*3^5*u) := by ring
      _ = _ := by rw [hw]; ring
  have modw : 3^r*(w+3^(m+5)*u)%2^t=R := by
    have decomp : 3^r*(w+3^(m+5)*u) =
        3^r*w+3^(r+(m+5))*i+2^t*(3^(r+(m+5))*j) := by
      unfold u; rw [pow_add 3 r]; ring
    rw [decomp,Nat.add_mul_mod_self_left]; exact sel
  have hpay := transfer cert hf form modw
  change Fits N (a+3^m*(b+width N*i+width N*(2^t*j))) ∧ _
  rw [Nat.add_assoc b,← Nat.mul_add]
  exact ⟨hf,hpay⟩

theorem merge42 : Merge 42 4007272290299 := by
  intro z hz
  have decomp := Nat.mod_add_div z (2^42)
  rw [hz] at decomp
  let l := z / 2^42
  have first : z-1=4007272290298+2^42*l := by unfold l; omega
  have second : 3^21*z-1=41917483537122290477696+2^42*(3^21*l) := by
    unfold l; omega
  rw [first,second,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[42] 4007272290298=85778390675 by decide +kernel,
      show shortcutSlope 42 4007272290298=3^23 by decide +kernel,
      show shortcutStep^[42] 41917483537122290477696=85778390675 by decide +kernel,
      show shortcutSlope 42 41917483537122290477696=3^2 by decide +kernel]
  ring

theorem paid42 {N m a : ℕ} (small : a<3^m) (room : m+27≤N) :
    ∃ s : ℕ, ∀ j<3^(N-m)/2^42,
      let k := a+3^m*(s+width N*(2^42*j))
      Fits N k ∧ S (buyer k) ∧ Paid (buyer k) :=
  every_address merge42 (by decide) small (by omega)

#print axioms every_address
#print axioms paid42
end CollatzConjecture.SparseRiseTransfer
