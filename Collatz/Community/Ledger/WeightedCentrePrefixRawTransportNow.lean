import Collatz.Community.Ledger.WeightedCentreFixedWordBatchNow

namespace CollatzConjecture.WeightedCentrePrefixRawTransportNow
open Function
open PreparedDebtConstructiveNow (S)
open WeightedCentreFixedWordBatchNow (batch)
set_option maxHeartbeats 5000000

/-- Remove a known actual prefix, add an even dilution, then independently
invert an arbitrary fixed negative-centre word. The contact count and clock
are exact. This bridges the 48 compatible prefix affine maps, rather than
requiring a separate trajectory lemma for each. -/
theorem transport (w : List Bool) (b n z x j m J o p B : ℕ)
    (hb : b < 2^w.length)
    (hfix : S w + 2^w.length*b = 3^w.count true*b)
    (hscale : 2^w.length ≤ 3^w.count true)
    (hz : 0<z) (hodd : b%2=1) (hbpos : 0<b)
    (hticks : 0<w.length*n) (hbig : 2*b+1≤(2:ℕ)^(w.length*n))
    (hj : j≤J)
    (bal : 3^(w.count true*n)*z=2^m*shortcutStep^[j] x+b)
    (hit : shortcutStep^[J] x=B)
    (pc : shortcutOddCount j x=o)
    (cnt : shortcutOddCount J x=p) :
    ∃ X : ℕ, X+b=2^(w.length*n)*z ∧ b<X ∧ 1<X ∧ X%2=1 ∧
      shortcutStep^[w.length*n+m+(J-j)] X=B ∧
      shortcutOddCount (w.length*n+m+(J-j)) X=p-o+w.count true*n := by
  let X := 2^(w.length*n)*z-b
  have hle : 2^(w.length*n)≤(2:ℕ)^(w.length*n)*z := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^(w.length*n)) (by omega : 1≤z)
  have hbX : X+b=2^(w.length*n)*z := by dsimp [X];omega
  have hd : (2:ℕ)∣2^(w.length*n)*z := by
    rw [show w.length*n=(w.length*n-1)+1 by omega,pow_succ]
    exact ⟨2^(w.length*n-1)*z,by ring⟩
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [←hbX,Nat.add_mod,hodd] at hm
  have hXodd : X%2=1 := by omega
  have hXbig : b<X := by dsimp [X];omega
  obtain ⟨hraw,craw⟩ := batch w b hb hfix hscale n z hz
  change shortcutStep^[w.length*n] X=3^(w.count true*n)*z-b at hraw
  change shortcutOddCount (w.length*n) X=w.count true*n at craw
  rw [bal,Nat.add_sub_cancel] at hraw
  let Q := shortcutStep^[j] x
  have suffix : shortcutStep^[J-j] Q=B := by
    have h := hit
    rw [show J=(J-j)+j by omega,iterate_add_apply] at h
    exact h
  have suffixCount : shortcutOddCount (J-j) Q=p-o := by
    have h := cnt
    rw [show J=j+(J-j) by omega,shortcutOddCount_iterate_add,pc] at h
    change o+shortcutOddCount (J-j) Q=p at h
    omega
  have evenHit : shortcutStep^[m] (2^m*Q)=Q := shortcutIterate_two_pow_mul m Q
  have evenCount : shortcutOddCount m (2^m*Q)=0 := shortcutOddCount_two_pow_mul m Q
  refine ⟨X,hbX,hXbig,by omega,hXodd,?_,?_⟩
  · rw [show w.length*n+m+(J-j)=(J-j)+(m+w.length*n) by omega,
      iterate_add_apply,iterate_add_apply,hraw]
    change shortcutStep^[J-j] (shortcutStep^[m] (2^m*Q))=B
    rw [evenHit,suffix]
  · rw [show w.length*n+m+(J-j)=w.length*n+(m+(J-j)) by omega,
      shortcutOddCount_iterate_add,craw,hraw,shortcutOddCount_iterate_add]
    change w.count true*n+(shortcutOddCount m (2^m*Q)+
      shortcutOddCount (J-j) (shortcutStep^[m] (2^m*Q)))=_
    rw [evenCount,evenHit,suffixCount]
    omega

/-- Supply any of the three known literal fixed words to the common transport. -/
def rot (b : ℕ) : List Bool :=
  if b=1 then [true] else if b=5 then [true,true,false] else [true,false,true]

theorem rot_data (b : ℕ) (hb : b=1 ∨ b=5 ∨ b=7) :
    b < 2^(rot b).length ∧
    S (rot b)+2^(rot b).length*b=3^(rot b).count true*b ∧
    (2:ℕ)^(rot b).length≤3^(rot b).count true := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

#print axioms transport
#print axioms rot_data
end CollatzConjecture.WeightedCentrePrefixRawTransportNow
