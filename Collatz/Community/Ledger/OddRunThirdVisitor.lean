import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.TriplingFixedHeightSparse

namespace CollatzConjecture.OddRunThirdVisitor
open Function
open private odd_tower from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private solve_mul from Collatz.Community.Ledger.TriplingFixedHeightSparse

/-- Two affine endpoint families meet after fourteen more shortcut steps. -/
theorem tail (t : ℕ) :
    shortcutStep^[14] (27*(7293+16384*t)-1) =
      shortcutStep^[14] ((7293+16384*t)-1) := by
  have left : 27*(7293+16384*t)-1=196910+2^14*(27*t) := by omega
  have right : (7293+16384*t)-1=7292+2^14*t := by omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow]
  have a : shortcutStep^[14] 196910 = 974 := by decide +kernel
  have b : shortcutStep^[14] 7292 = 974 := by decide +kernel
  have sa : shortcutSlope 14 196910 = 81 := by decide +kernel
  have sb : shortcutSlope 14 7292 = 2187 := by decide +kernel
  rw [a,b,sa,sb]
  omega

/-- The visitor removes three initial odd steps. Its size is one eighth of
the translated target, and both travel times grow with the initial run. -/
theorem meetsSmaller (r v t : ℕ) (vp : 0<v) (ap : 1<2^r*v)
    (phase : 3^r*v = 7293+16384*t) : MeetsSmaller (2^(r+3)*v-1) := by
  let a := 2^r*v-1
  let n := 2^(r+3)*v-1
  have clock : shortcutStep^[14+(r+3)] n = shortcutStep^[14+r] a := by
    dsimp only [n,a]
    rw [iterate_add_apply,odd_tower (r+3) v vp,iterate_add_apply,odd_tower r v vp]
    rw [pow_add]
    have e : 3^r*3^3*v=27*(3^r*v) := by ring
    rw [e,phase]
    exact tail t
  have size : 2^(r+3)*v=8*(2^r*v) := by rw [pow_add]; ring
  obtain ⟨i, lhs⟩ := exists_collatzIterate_eq_shortcutIterate (14+(r+3)) n
  obtain ⟨j, rhs⟩ := exists_collatzIterate_eq_shortcutIterate (14+r) a
  exact ⟨a,i,j,by dsimp [a]; omega,by dsimp [n,a]; omega,lhs.trans (clock.trans rhs.symm)⟩

#print axioms meetsSmaller

/-- The dyadic and ternary residues selected for the unbounded witness
are compatible with all the finite exclusions in the route predicate. -/
theorem representative_candidate : MixedShortcutCandidate 483327 := by
  unfold MixedShortcutCandidate MixedResidueCandidate HasShortShortcutDescent
  decide +kernel

/-- Positive starts certified by the three-step difference of odd-run lengths. -/
def Covered (n : ℕ) : Prop :=
  ∃ r v t : ℕ, 0<v ∧ 1<2^r*v ∧ 3^r*v=7293+16384*t ∧ n=2^(r+3)*v-1

/-- Earlier finite exclusions, followed by the variable-run certificate. -/
def Remaining (n : ℕ) : Prop := MixedShortcutCandidate n ∧ ¬ Covered n

theorem covered_meetsSmaller {n : ℕ} (h : Covered n) : MeetsSmaller n := by
  obtain ⟨r,v,t,vp,ap,h,rfl⟩ := h
  exact meetsSmaller r v t vp ap h

theorem collatz_iff_remaining :
    (∀ n : ℕ, 0<n → ∃ i, collatzStep^[i] n=1) ↔
      ∀ n : ℕ, 1<n → Remaining n → MeetsSmaller n := by
  constructor
  · intro h n hn _
    exact mixed_descent_of_collatz h n hn
  · intro h
    apply collatz_of_mixedShortcutCandidates
    intro n hn hc
    by_cases ok : Covered n
    · exact covered_meetsSmaller ok
    · exact h n hn ⟨hc,ok⟩

private theorem candidate_of_mod {n : ℕ} (h : n ≡ 483327 [MOD 8957952]) :
    MixedShortcutCandidate n := by
  have mods (m : ℕ) (d : m ∣ 8957952) : n%m=483327%m := h.of_dvd d
  obtain ⟨basic, short, rest⟩ := representative_candidate
  refine ⟨?_,?_,?_⟩
  · unfold MixedResidueCandidate at basic ⊢
    simpa only [mods 16 (by decide),mods 9 (by decide),mods 81 (by decide),
      mods 729 (by decide),mods 2187 (by decide)] using basic
  · rw [mods 4096 (by decide)]
    exact short
  · intro c hc
    have divs : ∀ a ∈ additionalShortcutMergers, a.modulus ∣ 8957952 := by decide +kernel
    rw [mods _ (divs c hc)]
    exact rest c hc

/-- At every initial run length r+3 ≥ 12, an entire cofactor progression
survives all the former tests and admits the three-step-shorter visitor. -/
theorem removed_progression (r : ℕ) (hr : 9≤r) :
    ∃ b : ℕ, 0<b ∧ ∀ k : ℕ,
      let n := 2^(r+3)*(b+35831808*k)-1
      MixedShortcutCandidate n ∧ Covered n := by
  obtain ⟨x, hx⟩ := solve_mul
    ((by decide : Nat.Coprime 3 16384).pow_left r) 7293
  obtain ⟨y, hy⟩ := solve_mul
    ((by decide : Nat.Coprime 2 2187).pow_left (r+3)) 1
  let co : Nat.Coprime 16384 2187 := by decide
  let c := Nat.chineseRemainder co x y
  refine ⟨c.val+35831808,by omega,?_⟩
  intro k
  let v := c.val+35831808+35831808*k
  let A := 2^(r+3)*v
  change MixedShortcutCandidate (A-1) ∧ Covered (A-1)
  have vp : 0<v := by dsimp only [v]; omega
  have vcon : v ≡ c.val [MOD 35831808] := by
    change (c.val+35831808+35831808*k)%35831808=c.val%35831808
    simp
  have dy : A ≡ 483328 [MOD 4096] := by
    have div : (2:ℕ)^12 ∣ 2^(r+3) := Nat.pow_dvd_pow 2 (by omega)
    have root : A ≡ 0 [MOD 4096] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)
    exact root.trans (by decide)
  have ter : A ≡ 483328 [MOD 2187] := by
    have vv := (vcon.of_dvd (by decide : 2187 ∣ 35831808)).trans c.prop.2
    exact ((vv.mul_left (2^(r+3))).trans hy).trans (by decide)
  have both : A ≡ 483328 [MOD 8957952] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 2187)).mp ⟨dy,ter⟩
  have positive : 0<A := Nat.mul_pos (by positivity) vp
  refine ⟨candidate_of_mod (both.sub (by omega : 1≤A) (by decide : 1≤483328) Nat.ModEq.rfl),?_⟩
  have vv := (vcon.of_dvd (by decide : 16384 ∣ 35831808)).trans c.prop.1
  have phase : 3^r*v%16384=7293 := (vv.mul_left (3^r)).trans hx
  have shape := Nat.mod_add_div (3^r*v) 16384
  rw [phase] at shape
  exact ⟨r,v,_,vp, (Nat.one_lt_two_pow (by omega : r≠0)).trans_le
    (Nat.le_mul_of_pos_right _ vp),shape.symm,rfl⟩

theorem cofinal_removed (N : ℕ) : ∃ n>N, MixedShortcutCandidate n ∧ Covered n := by
  obtain ⟨v,vp,h⟩ := removed_progression (N+9) (by omega)
  have hit := h 0
  simp only [Nat.mul_zero,Nat.add_zero] at hit
  refine ⟨_,?_,hit⟩
  have p : (N+9+3)<2^(N+9+3) := Nat.lt_two_pow_self
  have lower := Nat.le_mul_of_pos_right (2^(N+9+3)) vp
  omega

#print axioms cofinal_removed
#print axioms collatz_iff_remaining

end CollatzConjecture.OddRunThirdVisitor
