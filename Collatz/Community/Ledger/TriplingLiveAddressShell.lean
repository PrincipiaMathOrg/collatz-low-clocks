import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.TriplingSparsePaidBankShell
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonCount
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Finite request-ray transfer for the original ancestor address counts.
This bounds live physical sources without using a probabilistic estimate. -/
namespace CollatzConjecture.TriplingLiveAddressShell

open Finset TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open TriplingPhysicalBitHorizonCount FullHorizonOccupancy

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def sourceModulus (s c j : ℕ) : ℕ :=
  3^(multiplicity 3 s + (j-multiplicity 3 c))

private theorem sourceModulus_dvd {s c j : ℕ} (cn : c ≠ 0) :
    sourceModulus s c j ∣ s*(3^j / (3^j).gcd c) := by
  obtain ⟨e,ej,g⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (Nat.gcd_dvd_left (3^j) c)
  have ed : 3^e ∣ c := by rw [←g]; exact Nat.gcd_dvd_right _ _
  have ec := (multiplicity_dvd_iff_le cn).mp ed
  have rev : 3^(min j (multiplicity 3 c)) ∣ 3^e := by
    rw [←g]
    exact Nat.dvd_gcd (Nat.pow_dvd_pow 3 (min_le_left _ _))
      ((multiplicity_dvd_iff_le cn).mpr (min_le_right _ _))
  have re := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp rev
  have e_eq : e = min j (multiplicity 3 c) := le_antisymm (le_min ej ec) re
  have sub : j-e = j-multiplicity 3 c := by rw [e_eq]; omega
  rw [sourceModulus, g, Nat.pow_div ej (by decide), sub, pow_add]
  exact Nat.mul_dvd_mul (pow_multiplicity_dvd 3 s) (dvd_refl _)

private theorem offset_zero_of_no_odds {w : List Bool} (hz : odds w=0) : TriplingPhysicalBitHorizonWords.offset w=0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [odds] at hz
      simp [TriplingPhysicalBitHorizonWords.offset,ih hz]
    · simp [odds] at hz

private theorem no_odds_at_zero {w : List Bool} (hit : Address w 0) : odds w=0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hz := ih (tail_address b hit)
    cases b
    · exact hz
    · have off := offset_zero_of_no_odds hz
      simp [Address,odds,TriplingPhysicalBitHorizonWords.offset,hz,off,Nat.ModEq] at hit

/-- Two hits of the same physical word lie in a single ternary source class. -/
theorem source_congruence {a s b d f t t₀ : ℕ} {w : List Bool} (dp : 0<d) (fp : 0<f)
    (hit : Address w (f*(b+d*t)-1)) (hit₀ : Address w (f*(b+d*t₀)-1)) :
    a+s*t ≡ a+s*t₀ [MOD sourceModulus s (f*d) (odds w)] := by
  apply Nat.ModEq.of_dvd (sourceModulus_dvd (Nat.mul_pos fp dp).ne')
  by_cases no : odds w=0
  · have eq : s*(3^(odds w)/ (3^(odds w)).gcd (f*d))=s := by simp [no]
    rw [eq]
    have any : t ≡ t₀ [MOD 1] := by simp [Nat.ModEq,Nat.mod_one]
    simpa only [Nat.mul_one] using (any.mul_left' s).add_left a
  · have pos {x : ℕ} (h : Address w (x-1)) : 0 < x := by
      by_contra! hz
      have e : x-1=0 := by omega
      exact no (no_odds_at_zero (e ▸ h))
    have P := pos hit
    have P₀ := pos hit₀
    have cop : (3^(odds w)).Coprime (2^w.length) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    unfold Address at hit hit₀
    have same := (Nat.ModEq.cancel_left_of_coprime cop (hit.trans hit₀.symm)).add_right 1
    rw [Nat.sub_add_cancel P,Nat.sub_add_cancel P₀] at same
    have exp (x : ℕ) : f*(b+d*x)=f*b+(f*d)*x := by ring
    rw [exp,exp] at same
    have par := (one_class (A:=f*b) (C:=f*d) (t:=f*b+(f*d)*t₀) (m:=3^(odds w))
      (x₀:=t₀) (by positivity) (by rfl) t).mp same
    exact (par.mul_left' s).add_left a

noncomputable def wordParameters (T : Finset ℕ) (a s b d f M : ℕ) (w : List Bool) :
    Finset ℕ := by
  classical
  exact T.filter fun t => a+s*t ∈ Ico (2^M) (2^(M+1)) ∧ Live (a+s*t) ∧
    Address w (f*(b+d*t)-1)

def ballotBound (M Q : ℕ) : ℕ :=
  let L := M-Q.log2
  ∑ k ∈ range (L+1), ballotCount dyadicBarrier L k

theorem one_word_bound (T : Finset ℕ) (a s b d f M : ℕ) (w : List Bool)
    (sp : 0<s) (dp : 0<d) (fp : 0<f) :
    (wordParameters T a s b d f M w).card ≤ ballotBound M (sourceModulus s (f*d) (odds w)) := by
  classical
  let Q := sourceModulus s (f*d) (odds w)
  let X := wordParameters T a s b d f M w
  by_cases inhabited : X.Nonempty
  · obtain ⟨t₀,t₀_mem⟩ := inhabited
    have ht₀ := (mem_filter.mp t₀_mem).2.2.2
    have qp : 0<Q := by dsimp [Q,sourceModulus]; positivity
    have qc : Nat.Coprime 2 Q := (by decide : Nat.Coprime 2 3).pow_right _
    let target := (Ico (2^M) (2^(M+1))).filter
      (fun n => Live n ∧ n ≡ a+s*t₀ [MOD Q])
    have closed : Set.MapsTo (fun t => a+s*t) ↑X ↑target := by
      intro t ht
      obtain ⟨hs,hl,addr⟩ := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨hs,hl,source_congruence dp fp addr ht₀⟩
    have inj : Set.InjOn (fun t => a+s*t) ↑X := by
      intro u _ v _ eq
      exact Nat.eq_of_mul_eq_mul_left sp (Nat.add_left_cancel eq)
    exact (card_le_card_of_injOn (fun t => a+s*t) closed inj).trans
      (live_odd_modulus_ballot M Q (a+s*t₀) qc qp)
  · have h := not_nonempty_iff_eq_empty.mp inhabited
    change X.card ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _

noncomputable def addressedParameters (T : Finset ℕ) (F : Finset (List Bool))
    (a s b d f M : ℕ) : Finset ℕ := by
  classical
  exact T.filter fun t => a+s*t ∈ Ico (2^M) (2^(M+1)) ∧ Live (a+s*t) ∧
    ∃ w ∈ F, Address w (f*(b+d*t)-1)

/-- Sum the physical shell bound over any finite word set. In particular
the word set can consist of first crossings at a prescribed gain. -/
theorem finite_union_bound (T : Finset ℕ) (F : Finset (List Bool))
    (a s b d f M : ℕ) (sp : 0<s) (dp : 0<d) (fp : 0<f) :
    (addressedParameters T F a s b d f M).card ≤
      ∑ w ∈ F, ballotBound M (sourceModulus s (f*d) (odds w)) := by
  classical
  have incl : addressedParameters T F a s b d f M ⊆
      F.biUnion (wordParameters T a s b d f M) := by
    intro t ht
    obtain ⟨inT,hs,hl,w,inF,addr⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨w,inF,mem_filter.mpr ⟨inT,hs,hl,addr⟩⟩
  exact (card_le_card incl).trans (card_biUnion_le.trans
    (sum_le_sum (fun w _ => one_word_bound T a s b d f M w sp dp fp)))

#print axioms source_congruence
#print axioms one_word_bound
#print axioms finite_union_bound
end CollatzConjecture.TriplingLiveAddressShell
