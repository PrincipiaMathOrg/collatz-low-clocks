import Collatz.Community.Ledger.Row224InverseTerminal
import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlock
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CollatzConjecture.Row224InverseTerminalAddress

open ThreeRowsTwoDonorApplication (Paid)
open Row224InverseTerminal (target donorMass heightIndex exponent cofactor Test)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

private theorem exact_ternary {n Y v : ℕ} (vp : 0<v)
    (mass : 3^n*v=2^27*Y+1) (ad : (2^n*v-1)%9=1) :
    3^n ∣ 2^27*Y+1 ∧ ¬(3^(n+1) ∣ 2^27*Y+1) := by
  have pos : 0<(2:ℕ)^n*v := by positivity
  have unit : ¬3∣v := by
    intro d
    have e : 3∣2^n*v := dvd_mul_of_dvd_right d _
    have u := Nat.sub_add_cancel pos
    omega
  rw [← mass]
  constructor
  · exact dvd_mul_right _ _
  · rw [pow_succ]
    intro d
    exact unit (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(3:ℕ)^n) d)

theorem terminal_valuation {n Y v : ℕ} (vp : 0<v)
    (mass : 3^n*v=2^27*Y+1) (ad : (2^n*v-1)%9=1) :
    padicValNat 3 (2^27*Y+1)=n := by
  obtain ⟨low, high⟩ := exact_ternary vp mass ad
  have nonzero : 2^27*Y+1≠0 := Nat.succ_ne_zero _
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide : 3≠1) nonzero] at low high
  rw [Nat.padicValNat_def]
  omega

theorem target_of_entrance {B Y : ℕ} (entrance : 243*Y+485=512*B) : target B=Y := by
  unfold target
  rw [show 512*B-485=243*Y by omega, Nat.mul_div_cancel_left _ (by decide : 0<(243:ℕ))]

theorem test_of_mass {B Y v h : ℕ} (binary : B%4096=20) (entrance : 243*Y+485=512*B)
    (height : 11≤h) (vp : 0<v) (mass : 3^(144+3*h)*v=2^27*Y+1)
    (ad : (2^(144+3*h)*v-1)%9=1) : Test B := by
  have y := target_of_entrance entrance
  have d : donorMass B=2^27*Y+1 := by unfold donorMass; rw [y]
  have hi : heightIndex B=h := by
    unfold heightIndex
    rw [d, terminal_valuation vp mass ad]
    omega
  have ex : exponent B=144+3*h := by unfold exponent; rw [hi]
  have cv : cofactor B=v := by
    unfold cofactor
    rw [d, ex, ← mass, Nat.mul_div_cancel_left _ (by positivity)]
  unfold Test
  rw [y, hi, cv, ex, d]
  exact ⟨binary, entrance, height, vp, mass, ad⟩

/-- A single residue of the free index supplies both donor gates on the
entire ray, within any specified binary prefix. -/
theorem address (h f k₀ : ℕ) (height : 11≤h) :
    ∃ r < 3^(146+3*h), ∀ z,
      let k := k₀+2^f*(r+3^(146+3*h)*z)
      let B := 880660+995328*k
      let Y := 1855545+2^21*k
      k ≡ k₀ [MOD 2^f] ∧ B%4096=20 ∧ B=244+288*(3057+3456*k) ∧
      243*Y+485=512*B ∧
      padicValNat 3 (2^27*Y+1)=144+3*h ∧ Test B ∧ Paid B := by
  let n := 144+3*h
  let m := 3^(146+3*h)
  have mod_eq : 3^(n+2)=m := by
    dsimp only [n,m]
    congr 1
    omega
  obtain ⟨a, _, _, donor⟩ := OriginalPositiveCenterTwoBlock.address_class
    (m:=27) (n:=n) (H:=0) (b:=0) (by omega) (by decide)
  rw [mod_eq] at donor
  have cp : m.Coprime (2^21*2^f) := by
    dsimp only [m]
    rw [← pow_add]
    exact (by decide : Nat.Coprime 3 2).pow _ _
  obtain ⟨r, rb, pick⟩ := linear_class (p:=m) (a:=2^21*2^f)
    (b:=1855545+2^21*k₀) (t:=a) (by dsimp only [m]; positivity) cp
  refine ⟨r, rb, ?_⟩
  intro z
  dsimp only
  let q := r+m*z
  let k := k₀+2^f*q
  let B := 880660+995328*k
  let Y := 1855545+2^21*k
  have qclass : q ≡ r [MOD m] := by
    rw [show q=r+z*m by dsimp only [q]; rw [Nat.mul_comm]]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have yform : Y=(1855545+2^21*k₀)+(2^21*2^f)*q := by
    dsimp only [Y,k]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have phase : Y ≡ a [MOD m] := yform ▸ ((pick q).mpr qclass)
  obtain ⟨v,vp,mass,ad⟩ := donor Y phase
  have binary : B%4096=20 := by dsimp only [B]; omega
  have entrance : 243*Y+485=512*B := by dsimp only [Y,B]; omega
  change k ≡ k₀ [MOD 2^f] ∧ B%4096=20 ∧ B=244+288*(3057+3456*k) ∧
    243*Y+485=512*B ∧ padicValNat 3 (2^27*Y+1)=n ∧ Test B ∧ Paid B
  have kclass : k ≡ k₀ [MOD 2^f] := by
    rw [show k=k₀+q*2^f by dsimp only [k]; rw [Nat.mul_comm]]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have hit := test_of_mass binary entrance height vp mass ad
  exact ⟨kclass, binary,
    by dsimp only [B]; omega, entrance, terminal_valuation vp mass ad, hit,
    Row224InverseTerminal.test_paid hit⟩

private theorem physical_height {j k : ℕ}
    (phase : 215+243*k ≡ 2^j [MOD 2^(j+1)]) :
    2^(j+10) ∣ 56+72*(3057+3456*k) ∧ ¬(2^(j+11) ∣ 56+72*(3057+3456*k)) := by
  have chart : 56+72*(3057+3456*k)=2^10*(215+243*k) := by omega
  have lift := phase.mul_left' (2^10)
  rw [← pow_add, ← pow_add, ← chart] at lift
  have lit : j+11=10+(j+1) := by omega
  have lit' : j+10=10+j := by omega
  rw [←lit, ←lit'] at lift
  have pd : (2:ℕ)^(j+10) ∣ 2^(j+11) := pow_dvd_pow _ (by omega)
  have miss : ¬((2:ℕ)^(j+11) ∣ 2^(j+10)) := by
    intro d
    exact (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : j+10<j+11)).not_ge
      (Nat.le_of_dvd (by positivity) d)
  exact ⟨(lift.dvd_iff pd).mpr dvd_rfl, fun d => miss ((lift.dvd_iff dvd_rfl).mp d)⟩

/-- Every physical height from ten onward has cofinally many callbacks
at each prescribed donor depth. In particular j=9 and j=11 give
physical heights 19 and 21. -/
theorem cofinal_height (h j L : ℕ) (height : 11≤h) :
    ∃ i>L, 2^(j+10) ∣ 56+72*i ∧ ¬(2^(j+11) ∣ 56+72*i) ∧
      Test (244+288*i) ∧ padicValNat 3 (2^27*target (244+288*i)+1)=144+3*h ∧
      Paid (244+288*i) := by
  obtain ⟨k₀, _, choose⟩ := linear_class (p:=2^(j+1)) (a:=243) (b:=215) (t:=2^j)
    (by positivity) ((by decide : Nat.Coprime 2 243).pow_left _)
  obtain ⟨r, _, pick⟩ := address h (j+1) k₀ height
  let z := L+1
  let q := r+3^(146+3*h)*z
  let k := k₀+2^(j+1)*q
  obtain ⟨binary_prefix, _, chart, entrance, val, hit, paid⟩ := pick z
  have ph := (choose k).mpr binary_prefix
  obtain ⟨low, high⟩ := physical_height ph
  have geq : z≤q := (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _)
  have gek : q≤k := (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _)
  have large : L<3057+3456*k := by dsimp only [z] at geq; omega
  have valB : padicValNat 3 (2^27*target (244+288*(3057+3456*k))+1)=144+3*h := by
    rw [← chart, target_of_entrance entrance]
    exact val
  exact ⟨3057+3456*k, large, low, high, chart ▸ hit, valB, chart ▸ paid⟩

#print axioms test_of_mass
#print axioms address
#print axioms cofinal_height

end CollatzConjecture.Row224InverseTerminalAddress
