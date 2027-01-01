import Collatz.Community.Ledger.PureParityPrefixSearch

namespace CollatzConjecture.PureParityNormalizedCell
open Function PureParitySuffixBounds PureParityWordOrbit PureParityPrefixSearch Row224LowerOrbit

theorem wordThree (m x : ℕ) :
    orbitWord (m+3) (8*x) = [false,false,false] ++ orbitWord m x := by
  have even (y : ℕ) : parity (2*y) = false := by
    have h : (2*y)%2 = 0 := by omega
    simp [parity,h]
  have half (y : ℕ) : shortcutStep (2*y) = y := by
    rw [step_even' _ (by omega)]; omega
  rw [show 8*x = 2*(2*(2*x)) by ring]
  simp only [orbitWord,even,half,List.cons_append,List.nil_append]

theorem evenTernary (n : ℕ) (h : Even n) : (3:ℕ)^n % 8 = 1 := by
  obtain ⟨k,hk⟩ := h
  have hbase : Nat.ModEq 8 (3^2) 1 := by decide
  have lift := hbase.pow k
  have same : n = 2*k := by omega
  rw [same,pow_mul]
  simpa [Nat.ModEq] using lift

/-- Split off the common three initial halvings in the powers x+1≡1 (mod 8),
then check the remaining word using one common unannounced bit parameter. -/
theorem excludes (m gap inv ep ed : ℕ)
    (epClosed : m+3 ≤ ep) (edClosed : m+3 ≤ ed) (egap : ep = ed+gap)
    (peven : Even ep) (deven : Even ed) (inv8 : inv%8=1)
    (inverse : Nat.ModEq (2^(m+3)) (inv*3^gap) 1)
    (reject : search gap m [false,false,false] [false,false,false] ⟨0,1⟩ ⟨inv/8,inv⟩ = false) :
    shortcutStep^[m+3] (3^ep-1) ≠ shortcutStep^[m+3] (3^ed-1) := by
  intro contact
  obtain ⟨slope,hit⟩ := powerContact (m+3) ep ed epClosed edClosed contact
  let x := (3:ℕ)^ep/8
  let y := (3:ℕ)^ed/8
  let z := inv/8 + inv*x
  have pmod := evenTernary ep peven
  have dmod := evenTernary ed deven
  have xp : (3:ℕ)^ep = 8*x+1 := by
    have h := Nat.mod_add_div ((3:ℕ)^ep) 8
    rw [pmod] at h
    change (3:ℕ)^ep = 8*((3:ℕ)^ep/8)+1
    omega
  have yd : (3:ℕ)^ed = 8*y+1 := by
    have h := Nat.mod_add_div ((3:ℕ)^ed) 8
    rw [dmod] at h
    change (3:ℕ)^ed = 8*((3:ℕ)^ed/8)+1
    omega
  have seed : inv = 8*(inv/8)+1 := by
    have h := Nat.mod_add_div inv 8
    rw [inv8] at h
    omega
  have lifted := inverse.mul_right ((3:ℕ)^ed)
  rw [one_mul,mul_assoc,←pow_add,add_comm gap ed,←egap] at lifted
  have product : inv*3^ep = 8*z+1 := by
    calc
      _ = 8*(inv*x)+inv := by rw [xp]; ring
      _ = 8*(inv*x)+(8*(inv/8)+1) := congrArg (fun a => 8*(inv*x)+a) seed
      _ = _ := by unfold z; ring
  rw [product,yd] at lifted
  have plain := Nat.ModEq.add_right_cancel' 1 lifted
  change (8*z) % 2^(m+3) = (8*y) % 2^(m+3) at plain
  rw [show (2:ℕ)^(m+3) = 8*2^m by rw [pow_add]; ring,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at plain
  have modEq : z % 2^m = y % 2^m := Nat.eq_of_mul_eq_mul_left (by decide) plain
  have same : orbitWord m y = orbitWord m z := by
    rw [←wordModPow m z,modEq,wordModPow]
  have hx : (3:ℕ)^ep-1 = 8*x := by rw [xp]; omega
  have hy : (3:ℕ)^ed-1 = 8*y := by rw [yd]; omega
  rw [hx,hy,wordThree,wordThree,same] at slope hit
  have od : oddCount ([false,false,false] ++ orbitWord m z) =
      oddCount ([false,false,false] ++ orbitWord m x) + gap := by omega
  have accept := searchComplete gap m x [false,false,false] [false,false,false]
    ⟨0,1⟩ ⟨inv/8,inv⟩ rfl (by simpa [AffineInput.eval,z] using od)
    (by simpa [AffineInput.eval,z] using hit)
  rw [reject] at accept
  contradiction

#print axioms wordThree
#print axioms excludes
end CollatzConjecture.PureParityNormalizedCell
