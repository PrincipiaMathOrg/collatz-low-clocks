import Collatz.Community.Ledger.CompatibleCentrePacketActionNow

namespace CollatzConjecture.CompatibleCentreEqualSeedNow
open Function
open DirectGeneralCentrePairNow (Compatible)
open CompatibleCentrePacketActionNow
open DirectPrefixPackets (Atom)
open PreparedDebtConstructiveNow (actualWord actualWord_identity)
open PureIntegerRelayTail (a)
set_option maxHeartbeats 5000000

/-- The very same nine frozen witnesses as DirectPrefixPackets.nine_atoms,
with their additional numerical count bounds retained. No search over new
words, atoms, or physical grades. -/
theorem bounded_atoms (s : ℕ) (hs : s<9) :
    ∃ h o r x, 10≤h ∧ h≤20 ∧ 4≤o ∧ o≤8 ∧ 2*o≤h ∧
      Atom h o r x ∧ (x+12)%81=(2:ℕ)^(812+66*s)%81 := by
  interval_cases s
  · exact ⟨12,4,3682,73,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨15,7,18351,1225,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨12,4,1410,28,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨10,4,579,46,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨11,4,1613,64,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨12,6,2735,487,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨20,8,132460,829,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨13,5,3971,118,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨17,7,105234,1756,by decide,by decide,by decide,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

/-- For every mod-nine grade, an exact compatible pair with equal
counts and sufficient seed-bridge headroom. The equal counts make
the weighted physical phase initializer applicable. -/
theorem mod_nine_equal_seed (s : ℕ) (hs : s<9) :
    ∃ L U : List Bool, ∃ k A p : ℕ, 18≤k ∧ k≤28 ∧ 8≤p ∧ p≤12 ∧
      2*p≤k ∧ 0<A ∧ Compatible L U k A ∧
      L.count true=p ∧ U.count true=p ∧ 3*3^p≤4*(12*2^k+A) ∧
      (2:ℕ)^(a s+k) ≡ 12*2^k+A [MOD 81] := by
  obtain ⟨h,o,r,x,hlo,hhi,olo,ohi,hoc,atom,phase⟩ := bounded_atoms s hs
  let L := DirectJointCentreNow.lower
  let U := DirectJointCentreNow.upper
  have c : Compatible L U 8 49 := by unfold Compatible; decide +kernel
  obtain ⟨A',hA',c',_⟩ := packet_action atom c (by decide : 0<49)
  have ph : x+12 ≡ 2^(a s) [MOD 81] := by
    change (x+12)%81=(2:ℕ)^(812+66*s)%81
    exact phase
  have cl : L.count true=4 := by decide +kernel
  have cu : U.count true=4 := by decide +kernel
  have al := (actualWord_identity h r).2.1
  have au := (actualWord_identity h (9*r-1)).2.1
  rw [atom.clo] at al
  rw [atom.chi] at au
  have h3 : (3:ℕ)^(4+o)≤3^12 :=
    Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (by omega)
  have h2 : (2:ℕ)^18≤2^(8+h) :=
    Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (by omega)
  have hroom : 3*3^(4+o)≤4*(12*2^(8+h)+A') := by
    norm_num at h3 h2
    omega
  refine ⟨L++actualWord h r,U++actualWord h (9*r-1),8+h,A',4+o,
    by omega,by omega,by omega,by omega,by omega,hA',c',?_,?_,hroom,
    packet_phase atom c c' olo ph⟩
  · rw [List.count_append,cl,al]
  · rw [List.count_append,cu,au]

#print axioms bounded_atoms
#print axioms mod_nine_equal_seed
end CollatzConjecture.CompatibleCentreEqualSeedNow
