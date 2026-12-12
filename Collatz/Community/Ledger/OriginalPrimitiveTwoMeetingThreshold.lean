import Collatz.Community.Ledger.OriginalPrimitiveTripleClockLimit

/-! # Binary precision for two ordinary meetings of primitive pairs

Two balanced labels have the same pair of parity words at clocks
`i,j` exactly when their parents agree to `max i (j-11*k)` bits.
Two distinct actual contacts on that address force a uniform rule.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoMeetingThreshold
open Function
open OriginalRowZeroPrimitiveChains (mass)
open OriginalPrimitiveClockObstruction
local notation "T" => shortcutStep
set_option Elab.async false

private theorem mass_iff {d x y : ℕ} :
    mass x ≡ mass y [MOD 2^d] ↔ x ≡ y [MOD 2^d] :=
  ⟨fun h=>Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 139).pow_left d)
    (Nat.ModEq.add_right_cancel' 482 h),fun h=>(h.mul_left 139).add_right 482⟩

/-- Every available binary digit at the parent becomes one extra known
digit at the child, above the forced eleven per primitive edge. -/
theorem binary_iff {k d B C B' C' : ℕ} (one : Balance k B C) (two : Balance k B' C') :
    B ≡ B' [MOD 2^d] ↔ C ≡ C' [MOD 2^(d+11*k)] := by
  unfold Balance at one two
  constructor
  · intro parent
    have h:=(mass_iff.mpr parent).mul_left' (2^(11*k))
    rw [←one,←two,←pow_add,Nat.add_comm (11*k) d] at h
    exact mass_iff.mp (Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow _ _) h)
  · intro child
    have h:=(mass_iff.mpr child).mul_left (3^(7*k))
    rw [one,two,Nat.add_comm d (11*k),pow_add] at h
    exact mass_iff.mp (Nat.ModEq.mul_left_cancel' (by positivity) h)

theorem clock_address_iff {k i j B C B' C' : ℕ} (one : Balance k B C) (two : Balance k B' C') :
    (B ≡ B' [MOD 2^i] ∧ C ≡ C' [MOD 2^j]) ↔ B ≡ B' [MOD 2^(max i (j-11*k))] := by
  constructor
  · rintro ⟨parent,child⟩
    by_cases order : j-11*k≤ i
    · rwa [max_eq_left order]
    · rw [max_eq_right (by omega : i≤j-11*k)]
      exact (binary_iff one two).mpr (by rwa [Nat.sub_add_cancel (by omega : 11*k≤j)])
  · intro parent
    have child:=(binary_iff one two).mp parent
    have lower:=le_max_right i (j-11*k)
    exact ⟨parent.of_dvd (pow_dvd_pow 2 (le_max_left ..)),child.of_dvd (pow_dvd_pow 2 (by omega))⟩

private theorem interpolate {k B C u v : ℕ} (zero : Balance k B C) (one : Balance k (B+u) (C+v))
    (t : ℕ) : Balance k (B+u*t) (C+v*t) := by
  unfold Balance mass at *
  have eq : 3^(7*k)*v=2^(11*k)*u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<139)
    nlinarith only [zero,one]
  have scaled:=congrArg (fun n:ℕ=>139*t*n) eq
  change 139*t*(3^(7*k)*v)=139*t*(2^(11*k)*u) at scaled
  nlinarith only [zero,scaled]

/-- Only the two observed individual meetings and the exact root
precision are assumed. All subsequent translate meetings follow. -/
theorem two_hits {k i j B C B' C' : ℕ} (one : Balance k B C) (two : Balance k B' C')
    (order : B<B') (same : B ≡ B' [MOD 2^(max i (j-11*k))])
    (first : T^[i] B=T^[j] C) (second : T^[i] B'=T^[j] C') :
    j=i+11*k ∧ Cylinder k i B C := by
  obtain ⟨parent,child⟩:=(clock_address_iff one two).mpr same
  have lower : C≤C' := by
    by_contra! less
    have p : mass B < mass B' := by unfold mass;omega
    have q : mass C' < mass C := by unfold mass;omega
    have up:=Nat.mul_lt_mul_of_pos_left p (by positivity : 0<(2:ℕ)^(11*k))
    have down:=Nat.mul_lt_mul_of_pos_left q (by positivity : 0<(3:ℕ)^(7*k))
    unfold Balance at one two
    rw [one,two] at down
    omega
  obtain ⟨u,eq⟩:=(Nat.modEq_iff_dvd' order.le).mp parent
  obtain ⟨v,ep⟩:=(Nat.modEq_iff_dvd' lower).mp child
  have p : B'=B+2^i*u := by omega
  have q : C'=C+2^j*v := by omega
  rw [p,q] at two second
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,first] at second
  have rate:=Nat.add_left_cancel second
  apply clocks (by omega : 0<2^i*u) (interpolate one two)
  intro t
  rw [Nat.mul_assoc,Nat.mul_assoc (2^j),shortcutIterate_add_pow,shortcutIterate_add_pow,first,
    ←Nat.mul_assoc,←Nat.mul_assoc (shortcutSlope j C),rate]

/-- Outside the allowable clock and depth range there is at most one
meeting pair on each root residue class of the stated modulus. -/
theorem unique_on_address {k i j B C B' C' : ℕ} (one : Balance k B C) (two : Balance k B' C')
    (same : B ≡ B' [MOD 2^(max i (j-11*k))]) (first : T^[i] B=T^[j] C)
    (second : T^[i] B'=T^[j] C') (excluded : j≠i+11*k ∨ i+2<k) : B=B' ∧ C=C' := by
  have impossible {P Q : ℕ} (bal : Balance k P Q) (time : j=i+11*k) (all : Cylinder k i P Q) : False := by
    have limit:=(depth_bound bal all).2
    rcases excluded with no|long
    · exact no time
    · omega
  rcases lt_trichotomy B B' with small|eq|large
  · obtain ⟨time,all⟩:=two_hits one two small same first second
    exact False.elim (impossible one time all)
  · subst B'
    have scaled:=one.trans two.symm
    have child:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^(7*k)) scaled
    unfold mass at child
    exact ⟨rfl,by omega⟩
  · obtain ⟨time,all⟩:=two_hits two one large same.symm second first
    exact False.elim (impossible two time all)

/-- The bound counts actual pairs over the whole natural domain, across
all compatible arithmetic progressions. For synchronized clocks it is
at most `2^i`, independently of the excess chain depth. -/
theorem population_bound {k i j : ℕ} (pairs : Finset (ℕ×ℕ))
    (valid : ∀ p ∈ pairs, Balance k p.1 p.2 ∧ T^[i] p.1=T^[j] p.2)
    (excluded : j≠i+11*k ∨ i+2<k) : pairs.card≤2^(max i (j-11*k)) := by
  let m:=2^(max i (j-11*k))
  have positive : 0 < m := by dsimp [m];positivity
  change pairs.card ≤ m
  rw [←Finset.card_range m]
  apply Finset.card_le_card_of_injOn (fun p:ℕ×ℕ=>p.1%m)
  · exact fun p _=>Finset.mem_range.mpr (Nat.mod_lt p.1 positive)
  · intro a ha b hb same
    obtain ⟨one,first⟩:=valid a ha
    obtain ⟨two,second⟩:=valid b hb
    obtain ⟨root,child⟩:=unique_on_address one two same first second excluded
    exact Prod.ext root child

/-- On the entire binary address of the triple, at most one individual
balanced pair can meet at the synchronized clocks of any depth above two. -/
theorem triple_unique {k B C B' C' : ℕ} (deep : 2<k) (one : Balance k B C) (two : Balance k B' C')
    (phase : B ≡ 632988715690 [MOD 2^45]) (phase' : B' ≡ 632988715690 [MOD 2^45])
    (first : T^[45] B=T^[45+11*k] C) (second : T^[45] B'=T^[45+11*k] C') : B=B' ∧ C=C' := by
  have same : B ≡ B' [MOD 2^(max 45 (45+11*k-11*k))] := by
    simpa only [Nat.add_sub_cancel,max_self] using phase.trans phase'.symm
  rcases lt_trichotomy B B' with small|eq|large
  · have all:=(two_hits one two small same first second).2
    exact False.elim (deep.not_ge ((OriginalPrimitiveTripleClockLimit.exact_depth one phase).mp all))
  · subst B'
    have child:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^(7*k)) (one.trans two.symm)
    unfold mass at child
    exact ⟨rfl,by omega⟩
  · have all:=(two_hits two one large same.symm second first).2
    exact False.elim (deep.not_ge ((OriginalPrimitiveTripleClockLimit.exact_depth two phase').mp all))

#print axioms binary_iff
#print axioms clock_address_iff
#print axioms two_hits
#print axioms unique_on_address
#print axioms population_bound
#print axioms triple_unique
end CollatzConjecture.OriginalPrimitiveTwoMeetingThreshold
