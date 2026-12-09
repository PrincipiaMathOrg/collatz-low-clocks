import Collatz.Community.Ledger.ReflectedPrefixTransport
import Collatz.Ledger.DirectSignedCycleGate

/-! Consume the original direct signed gate without modifying its source.
The arbitrary-negative-prefix argument is credited to the descent notes;
ReflectedPrefixTransport supplies its uniform integral pullback theorem.
Universal entry into this family is not proved. GPT-6.1-Sol, C10. -/
namespace CollatzConjecture.ReflectedPrefixTransport
open Function ReflectedCollatz
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Every arbitrary signed precursor of -17 is covered when its positive
shadow enters the original direct gate. No convergence or bounded-depth
assumption occurs. The complementary gate-entry obligation stays open. -/
theorem seventeen_prefix_smaller {H c n q : ℕ} (hn : 1<n) (hc : 0<c)
    (hsource : n+c=2^H*q) (hend : step^[H] c=17)
    (hgate : shortcutStep^[H] n%2^24=10639) : MeetsSmaller n := by
  let b := shortcutStep^[H] n
  let v := (b+9)/8
  have hb : b=10639+2^24*(b/2^24) := by
    change b%2^24=10639 at hgate
    omega
  have hpos : 0<v := by dsimp [v];rw [hb];omega
  have hshift : 2^3*(v+1)=b+17 := by dsimp [v];rw [hb];omega
  have hjoin := directSignedCycleGate_of_residue hgate
  dsimp only at hjoin
  apply gate_merger (H:=H) (c:=c) (q:=q) (d:=17) (s:=3)
    (v:=v) (G:=24) (L:=21) hc hsource hend hpos hshift
  · exact hjoin.2.1.trans hjoin.2.2.symm
  · norm_num
    omega

/-- The unique dyadic cofactor class needed by a given negative word.
The modular inverse exists for every odd count. -/
noncomputable def gateRoot (K : ℕ) : ℕ :=
  (((3^K : ℕ) : ZMod (2^24))⁻¹*(10656 : ZMod (2^24))).val

theorem gateRoot_spec (K : ℕ) : (3^K*gateRoot K)%2^24=10656 := by
  let A : ℕ := 3^K
  let z : ZMod (2^24) := (A : ZMod (2^24))⁻¹*10656
  have hcop : A.Coprime (2^24) :=
    (by decide : Nat.Coprime 3 2).pow K 24
  have he : ((A*z.val : ℕ) : ZMod (2^24))=10656 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (A : ZMod (2^24))*((A : ZMod (2^24))⁻¹*10656)=10656
    rw [←mul_assoc,ZMod.coe_mul_inv_eq_one A hcop,one_mul]
  have hh := congrArg (fun x : ZMod (2^24) => x.val) he
  have hv : (10656 : ZMod (2^24)).val=10656 := by decide +kernel
  rw [ZMod.val_natCast,hv] at hh
  exact hh

/-- A nonempty all-height progression for EVERY actual negative prefix.
The large offset only ensures positive sources for arbitrary centers. -/
noncomputable def source (H c t : ℕ) : ℕ :=
  2^H*(gateRoot (oddCount H c)+2^24*(c+1+t))-c

theorem source_size (H c t : ℕ) : t+2 ≤ source H c t := by
  let Q := gateRoot (oddCount H c)+2^24*(c+1+t)
  have hQ : c+t+2 ≤ Q := by dsimp [Q];omega
  have hmul : Q ≤ 2^H*Q := Nat.le_mul_of_pos_left Q (by positivity)
  change t+2 ≤ 2^H*Q-c
  omega

theorem source_balance (H c t : ℕ) :
    source H c t+c=2^H*(gateRoot (oddCount H c)+2^24*(c+1+t)) := by
  have hs := source_size H c t
  dsimp [source] at *
  omega

theorem source_gate {H c : ℕ} (hc : 0 < c) (hend : step^[H] c=17) (t : ℕ) :
    shortcutStep^[H] (source H c t)%2^24=10639 := by
  let K := oddCount H c
  let Q := gateRoot K+2^24*(c+1+t)
  have hpair : shortcutStep^[H] (source H c t)+17=3^K*Q := by
    simpa only [hend,K,Q] using paired_iterate H hc (source_balance H c t)
  have he : 3^K*Q=3^K*gateRoot K+2^24*(3^K*(c+1+t)) := by dsimp [Q];ring
  have hm : (3^K*Q)%2^24=10656 := by
    rw [he]
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.add_zero,
      Nat.mod_mod,Nat.zero_mod] using gateRoot_spec K
  rw [←hpair] at hm
  omega

/-- Uniform family elimination, without a caller-supplied gate test,
positive-orbit trace, convergence oracle or a bound on the prefix length. -/
theorem all_negative_prefixes {H c : ℕ} (hc : 0 < c)
    (hend : step^[H] c=17) (t : ℕ) : MeetsSmaller (source H c t) := by
  apply seventeen_prefix_smaller (by have := source_size H c t;omega) hc
    (source_balance H c t) hend (source_gate hc hend t)

theorem arbitrarily_large_sources {H c : ℕ} (hc : 0 < c)
    (hend : step^[H] c=17) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ MeetsSmaller n := by
  exact ⟨source H c B,by have := source_size H c B;omega,all_negative_prefixes hc hend B⟩

#print axioms seventeen_prefix_smaller
#print axioms gateRoot_spec
#print axioms source_gate
#print axioms all_negative_prefixes
#print axioms arbitrarily_large_sources
end CollatzConjecture.ReflectedPrefixTransport
