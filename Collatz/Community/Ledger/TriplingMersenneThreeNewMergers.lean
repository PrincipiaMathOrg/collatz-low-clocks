import Collatz.Community.Ledger.TriplingMersenneSupport

/-! Three height-15 mergers beyond the two height-14 classes.
The physical center and affine clock argument follow @adriendeliege's
`TriplingSparseMersenneProgressions.common_endpoint`. The sparse
membership proof is @edwinhou's `TriplingMersenneSupport.in_sparse`. -/

namespace CollatzConjecture.TriplingMersenneThreeNewMergers

open Function TriplingAffineRoute TriplingMersenneArithmetic TriplingOneFamilySparseRequests
set_option maxRecDepth 10000

def Selected (j : ℕ) : Prop := j%4096=1795 ∨ j%4096=2979 ∨ j%4096=3794

theorem distinct_from_fourteen {j : ℕ} (h : Selected j) : j%2048≠210 ∧ j%2048≠419 := by
  unfold Selected at h
  omega

private theorem residue_at {j r : ℕ} (hr : j%4096=r) :
    3^(250+4374*j) ≡ 29033*3097^r [MOD 32768] := by
  have b : (3:ℕ)^4374 ≡ 3097 [MOD 32768] := by decide +kernel
  have g : (3:ℕ)^250 ≡ 29033 [MOD 32768] := by decide +kernel
  have per : (3097:ℕ)^4096 ≡ 1 [MOD 32768] := by decide +kernel
  rw [pow_add, pow_mul]
  apply g.mul
  apply (b.pow j).trans
  have e : j=r+4096*(j/4096) := by omega
  conv_lhs => rw [e, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (Nat.ModEq.refl (3097^r)).mul (per.pow (j/4096))

theorem residue_arms (j : ℕ) :
    (j%4096=1795 → 3^(exponent j-3)%32768=19889) ∧
    (j%4096=2979 → 3^(exponent j-3)%32768=22705) ∧
    (j%4096=3794 → 3^(exponent j-3)%32768=14041) := by
  rw [show exponent j-3=250+4374*j by unfold exponent; omega]
  exact ⟨fun h => (residue_at h).trans (by decide +kernel : 29033*3097^1795 ≡ 19889 [MOD 32768]),
    fun h => (residue_at h).trans (by decide +kernel : 29033*3097^2979 ≡ 22705 [MOD 32768]),
    fun h => (residue_at h).trans (by decide +kernel : 29033*3097^3794 ≡ 14041 [MOD 32768])⟩

private theorem cell (x r v s : ℕ) (hr : x%32768=r) (pos : 0<r)
    (la : shortcutStep^[15] (r-1)=v) (ra : shortcutStep^[15] (27*r-1)=v)
    (ls : shortcutSlope 15 (r-1)=27*s) (rs : shortcutSlope 15 (27*r-1)=s) :
    shortcutStep^[15] (x-1)=shortcutStep^[15] (27*x-1) := by
  have left : x-1 = (r-1)+2^15*(x/32768) := by omega
  have right : 27*x-1 = (27*r-1)+2^15*(27*(x/32768)) := by omega
  rw [left,right,shortcutIterate_add_pow 15 (r-1),shortcutIterate_add_pow 15 (27*r-1),
    la,ra,ls,rs]
  ring

theorem post_merger {x : ℕ} (h : x%32768=19889 ∨ x%32768=22705 ∨ x%32768=14041) :
    shortcutStep^[15] (x-1)=shortcutStep^[15] (27*x-1) := by
  rcases h with h|h|h
  · exact cell x 19889 443 27 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cell x 22705 506 27 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cell x 14041 938 81 h (by decide) (by decide) (by decide) (by decide) (by decide)

theorem physical_endpoint (j : ℕ) (sel : Selected j) :
    shortcutStep^[exponent j+20] (10+144*parentIndex j) =
      shortcutStep^[exponent j+20] (9*(10+144*parentIndex j)-1) := by
  let L := 245+4374*j
  let B := 10+144*parentIndex j
  have p : 0<2^L := by positivity
  have hp := power_eq j
  rw [show exponent j+1=9+L by dsimp [exponent,L]; omega,pow_add] at hp
  norm_num at hp
  have shape : 3*B+34=8192*2^L := by dsimp [B]; omega
  have l := shortcutIterate_add_pow 5 10 (B/32)
  have r := shortcutIterate_add_pow 13 8089 (3*2^L-1)
  have lower : shortcutStep^[5] B=2^(L+8)*1-1 := by
    rw [show B=10+2^5*(B/32) by omega,l,show shortcutStep^[5] 10=1 by decide,
      show shortcutSlope 5 10=3 by decide,pow_add]
    norm_num
    omega
  have upper : shortcutStep^[13] (9*B-1)=2^L*243-1 := by
    rw [show 9*B-1=8089+2^13*(3*2^L-1) by omega,r,
      show shortcutStep^[13] 8089=80 by decide,show shortcutSlope 13 8089=81 by decide]
    omega
  have lc : shortcutStep^[L+13] B=27*3^(L+5)-1 := by
    rw [show L+13=(L+8)+5 by omega,iterate_add_apply,lower,adaptive_odd_shift _ _ (by decide)]
    rw [show L+8=(L+5)+3 by omega,pow_add]
    norm_num
    omega
  have rc : shortcutStep^[L+13] (9*B-1)=3^(L+5)-1 := by
    rw [iterate_add_apply,upper,adaptive_odd_shift _ _ (by decide),pow_add (3:ℕ) L 5,
      show (3:ℕ)^5=243 by decide]
  change shortcutStep^[exponent j+20] B = shortcutStep^[exponent j+20] (9*B-1)
  rw [show exponent j+20=15+(L+13) by dsimp [exponent,L]; omega,
    iterate_add_apply _ 15 (L+13),iterate_add_apply _ 15 (L+13),lc,rc]
  apply Eq.symm
  apply post_merger
  rw [show L+5=exponent j-3 by dsimp [exponent,L]; omega]
  obtain ⟨a,b,c⟩ := residue_arms j
  exact sel.elim (fun h => Or.inl (a h)) (fun h => Or.inr (h.imp b c))

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ n x, P x ↔ P (shortcutStep^[n] x)
  | 0,_ => Iff.rfl
  | n+1,x => by rw [iterate_succ_apply]; exact (hp x).trans (iter_label hp n _)

theorem sparse_and_Q (j : ℕ) (sel : Selected j) :
    TriplingMersenneSupport.S (10+144*parentIndex j) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P (10+144*parentIndex j) := by
  refine ⟨TriplingMersenneSupport.in_sparse j, fun P hp => ?_⟩
  have left := iter_label hp (exponent j+20) (10+144*parentIndex j)
  have right := iter_label hp (exponent j+20) (9*(10+144*parentIndex j)-1)
  rw [physical_endpoint j sel] at left
  exact left.trans right.symm

#print axioms distinct_from_fourteen
#print axioms residue_arms
#print axioms post_merger
#print axioms physical_endpoint
#print axioms sparse_and_Q
end CollatzConjecture.TriplingMersenneThreeNewMergers
