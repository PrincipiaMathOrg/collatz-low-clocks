import Collatz.Community.Ledger.ThreeHeightSixPositiveResidual
import Collatz.Community.Ledger.TriplingSpectrumPhaseGaps
import Collatz.Community.Ledger.TriplingBareNegativeOne48
import Collatz.Community.Ledger.TriplingFiniteHighScalingBasis

namespace CollatzConjecture.ThreePositiveGradeProjection
open private period_of_one from Collatz.Community.Ledger.TriplingSpectrumPhaseGaps


private theorem unit_one_three (k : ℕ) : ¬3∣1+3*k := by omega

private theorem odd_after_double (a z : ℕ) (h : 1+2*a=3*z) : z%2=1 := by omega

private theorem odd_before_double (a z c : ℕ) (hc : c%2=1) (h : 2*a=1+c*z) : Odd z := by
  have p : (c*z)%2=1 := by omega
  rw [Nat.mul_mod, hc, one_mul, Nat.mod_mod] at p
  exact Nat.odd_iff.mpr p

private def unitIndex (r : ℕ) (hr : r < 177147) (_hu : r % 3 ≠ 0) : Fin 118098 :=
  ⟨2*(r/3) + (r%3-1), by omega⟩

private theorem unitIndex_injective {a b : ℕ} {ha : a<177147} {hb : b<177147}
    {pa : a%3≠0} {pb : b%3≠0}
    (e : unitIndex a ha pa = unitIndex b hb pb) : a = b := by
  have ev := congrArg Fin.val e
  change 2*(a/3)+(a%3-1)=2*(b/3)+(b%3-1) at ev
  omega

private theorem three_coprime {w : ℕ} (pw : w%3≠0) : Nat.Coprime 3 w := by
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
  simpa only [Nat.dvd_iff_mod_eq_zero] using pw

private theorem residue_unit (w i : ℕ) (pw : w%3≠0) :
    ((2^i*w)%177147)%3≠0 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 177147)]
  have c := ((by decide : Nat.Coprime 3 2).pow_right i).mul_right (three_coprime pw)
  exact fun h => (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp c
    (Nat.dvd_iff_mod_eq_zero.mpr h)

private theorem phase_separation {w i j : ℕ} (pw : w%3≠0) (ij : i<j)
    (hi : 2^i*w ≡ 2^j*w [MOD 177147]) : 118098 ≤ j-i := by
  have c := (((by decide : Nat.Coprime 3 2).pow_right i).mul_right
    (three_coprime pw)).pow_left 11
  have e : j = i + (j-i) := by omega
  have z : (2^i*w)*1 ≡ (2^i*w)*2^(j-i) [MOD 177147] := by
    rw [mul_one, show (2^i*w)*2^(j-i)=2^j*w by
      conv_rhs => rw [e, pow_add]
      ring]
    exact hi
  have w1 : 1 ≡ 2^(j-i) [MOD 3^11] :=
    Nat.ModEq.cancel_left_of_coprime c z
  have p := period_of_one (s:=11) (k:=j-i) (by decide) w1.symm
  exact Nat.le_of_dvd (by omega) p

theorem covers_units (w r : ℕ) (pw : w%3≠0) (hr : r<177147) (pr : r%3≠0) :
    ∃ i<118098, 2^i*w ≡ r [MOD 177147] := by
  let f : Fin 118098 → Fin 118098 := fun i =>
    unitIndex ((2^i.val*w)%177147) (Nat.mod_lt _ (by decide)) (residue_unit w i.val pw)
  have inj : Function.Injective f := by
    intro i j h
    have same : 2^i.val*w ≡ 2^j.val*w [MOD 177147] := unitIndex_injective h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · have lower := phase_separation pw lt same
      omega
    · exact eq
    · have lower := phase_separation pw gt same.symm
      omega
  obtain ⟨i,hi⟩ := Finite.injective_iff_surjective.mp inj (unitIndex r hr pr)
  refine ⟨i.val,i.isLt,?_⟩
  have z := unitIndex_injective hi
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using z

private theorem period118098 : (2:ℕ)^118098 ≡ 1 [MOD 177147] := by
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The e=0, t=0 mod 81 ray projects onto every odd positive 3-unit
at arbitrarily large positive grade. -/
theorem large_coordinate (w N : ℕ) (wp : 0<w) (_wo : w%2=1) (wu : w%3≠0) :
    ∃ t u h : ℕ, N≤h ∧ 3≤h ∧ t%81=0 ∧
      0<u ∧ u%2=1 ∧ u%3≠0 ∧ u=449+729*t ∧
      1+2^(h-1)*w=3*u ∧
      (9+16*t)%27≠25 ∧ (9+16*t)%81≠66 := by
  obtain ⟨i,_,hi⟩ := covers_units w 1346 wu (by decide) (by decide)
  let d := i + 118098*(N+1)
  have big : max N 20 ≤ d := by dsimp [d]; omega
  have d20 : 20 ≤ d := (le_max_right _ _).trans big
  have phase : 2^d*w ≡ 1346 [MOD 177147] := by
    dsimp [d]
    rw [pow_add, pow_mul, mul_right_comm]
    calc
      (2^i*w)*((2^118098)^(N+1)) ≡ (2^i*w)*1 [MOD 177147] := by
        simpa only [one_pow] using (period118098.pow (N+1)).mul_left (2^i*w)
      _ ≡ 1346 [MOD 177147] := by simpa only [mul_one] using hi
  have lower : 1346 ≤ 2^d*w := by
    have a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) d20
    have b := Nat.le_mul_of_pos_right (2^d) wp
    norm_num at a
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' lower).mp phase.symm
  let t := 81*j
  let u := 449 + 729*t
  have hu : 1+2^d*w = 3*u := by dsimp [u,t]; omega
  have hd : 1≤d := by omega
  have ev : 2^d*w=2*(2^(d-1)*w) := by
    conv_lhs => rw [show d=(d-1)+1 by omega, pow_succ]
    ring
  have hN : N ≤ d+1 := Nat.le_succ_of_le ((le_max_left N 20).trans big)
  have h3 : 3 ≤ d+1 := Nat.le_succ_of_le ((by decide : 3≤20).trans d20)
  have hmod : t%81=0 := by dsimp [t]; omega
  have hup : 0<u := by dsimp [u]; omega
  have huo : u%2=1 := odd_after_double (2^(d-1)*w) u (by rwa [ev] at hu)
  have hu3 : u%3≠0 := by dsimp [u,t]; omega
  have hs27 : (9+16*t)%27≠25 := by dsimp [t]; omega
  have hs81 : (9+16*t)%81≠66 := by dsimp [t]; omega
  refine ⟨t,u,d+1,hN,h3,hmod,hup,huo,hu3,rfl, ?_,hs27,hs81⟩
  simpa only [Nat.add_sub_cancel] using hu

theorem coordinate_fingerprint {t e u h w : ℕ}
    (com : 2^e*u=449+729*t) (pos : 3≤h)
    (label : 1+2^(h-1)*w=3^(e+1)*u) :
    (2^h*w)%81 = if e=0 then 19 else if e=1 then 70 else if e=2 then 25 else 79 := by
  have sh : 2^h*w=2*(2^(h-1)*w) := by
    conv_lhs => rw [show h=(h-1)+1 by omega, pow_succ]
    ring
  have id : 2^h*w+2=2*3^(e+1)*u := by
    calc
      _ = 2*(1+2^(h-1)*w) := by omega
      _ = _ := by rw [label]; ring
  by_cases e0 : e = 0
  · subst e
    norm_num at com id ⊢
    omega
  by_cases e1 : e = 1
  · subst e
    norm_num at com id ⊢
    omega
  by_cases e2 : e = 2
  · subst e
    norm_num at com id ⊢
    omega
  have p : 81 ∣ (3:ℕ)^(e+1) := by
    change 3^4 ∣ (3:ℕ)^(e+1)
    exact Nat.pow_dvd_pow 3 (by omega)
  have c : 81 ∣ 2^h*w+2 := by
    rw [id, mul_comm 2, mul_assoc]
    exact p.trans (dvd_mul_right _ _)
  simp only [ite_eq_right e0, ite_eq_right e1, ite_eq_right e2]
  omega


/-- The exact height-three coordinates of the first grade ladder anchor. -/
theorem first_anchor_coordinate (n : ℕ) :
    let t := 1 + 4194304*n
    let u := 589 + 1528823808*n
    let w := 1325 + 3439853568*n
    ThreeSourceNormalForms.D 26 n = 2836+4608*t ∧
      2*u=449+729*t ∧ 1+4*w=9*u ∧
      0<u ∧ u%2=1 ∧ u%3≠0 ∧ 0<w ∧ w%2=1 ∧ w%3≠0 := by
  dsimp [ThreeSourceNormalForms.D]
  norm_num
  omega

/-- One uniform anchor makes all grades at least 26 have the same label. -/
theorem high_grades {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (anchor : ∀ n, P (ThreeSourceNormalForms.D 26 n) ↔ P (9*ThreeSourceNormalForms.D 26 n-1))
    (G n : ℕ) (hG : 26≤G) :
    P (1+2^26*n) ↔ P (1+2^G*n) := by
  have adj (g : ℕ) (hg : 26≤g) :
      P (1+2^g*n) ↔ P (1+2^(g+1)*n) := by
    have z := (ThreeSourceNormalForms.ladder hp 26 (2^(g-26)*n) le_rfl).mp
      (anchor (2^(g-26)*n))
    rw [←Nat.mul_assoc,←pow_add,←Nat.mul_assoc,←pow_add,
      show 26+(g-26)=g by omega, show 26+1+(g-26)=g+1 by omega] at z
    exact z
  have z := ThreeSourceNormalForms.chain (X:=fun g => P (1+2^g*n)) 26 (G-26)
    (fun g h _ => adj g h)
  rwa [show 26+(G-26)=G by omega] at z

/-- The uniform law at the floor determines every high label from the
odd 3-unit cofactor, even when the given coefficient is not a unit. -/
theorem normalized_high {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (anchor : ∀ n, P (ThreeSourceNormalForms.D 26 n) ↔ P (9*ThreeSourceNormalForms.D 26 n-1))
    (uniform : ∀ w, 0<w → w%2=1 → w%3≠0 → (P w ↔ P (1+2^26*w)))
    (G d e w : ℕ) (hG : 26≤G) (wp : 0<w) (wo : w%2=1) (wu : w%3≠0) :
    P (1+2^G*(2^d*3^e*w)) ↔ P w := by
  rw [show 1+2^G*(2^d*3^e*w)=1+2^(G+d)*3^e*w by rw [pow_add]; ring]
  exact (ThreeGradeLadder.grade_transport hp e (G+d) w).trans
    (((high_grades hp anchor (G+d+2*e) w (by omega)).symm).trans (uniform w wp wo wu).symm)


#print axioms first_anchor_coordinate
#print axioms high_grades
#print axioms normalized_high
#print axioms covers_units
#print axioms large_coordinate
#print axioms coordinate_fingerprint
end CollatzConjecture.ThreePositiveGradeProjection

namespace CollatzConjecture.ThreePositiveGradeProjection
open private shallow_two shallow_three from Collatz.Community.Ledger.ThreeShallowMergeResidual

private abbrev Q (P : ℕ → Prop) (b : ℕ) := P b ↔ P (9*b-1)
private abbrev A (P : ℕ → Prop) (h w : ℕ) := P w ↔ P (1+2^h*w)

def CCoord (t e u h w : ℕ) : Prop :=
  0<u ∧ u%2=1 ∧ u%3≠0 ∧ 0<w ∧ w%2=1 ∧ w%3≠0 ∧ 3≤h ∧
    2^e*u=449+729*t ∧ 1+2^(h-1)*w=3^(e+1)*u

def shallow (k : ℕ) : Prop := k%27=25 ∨ k%81=66

def Low224 (P : ℕ → Prop) : Prop :=
  ∀ k, ¬2^28 ∣ 56+72*k → ¬shallow k → k%16≠9 → Q P (244+288*k)

def Low303 (P : ℕ → Prop) : Prop :=
  ∀ i, ¬2^27 ∣ 272+432*i → Q P (91+144*i)

def Low314 (P : ℕ → Prop) : Prop :=
  ∀ z, ¬2^26 ∣ 46+162*z → Q P (82+288*z)

def Clause32 (P : ℕ → Prop) : Prop :=
  ∀ t e u h w, CCoord t e u h w → ¬shallow (9+16*t) → A P (min h 32) w

def SmallGrades (P : ℕ → Prop) : Prop :=
  ∀ t e u h w, CCoord t e u h w → ¬shallow (9+16*t) → h<26 → A P h w

def Uniform26 (P : ℕ → Prop) : Prop :=
  ∀ w, 0<w → w%2=1 → w%3≠0 → A P 26 w

private theorem shallow_recovery {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (low : Low303 P) (k : ℕ) (h : shallow k) : Q P (244+288*k) := by
  rcases h with h | h
  · let v := k/27
    have hv : k=25+27*v := by dsimp [v]; omega
    have hv' : ¬2^27 ∣ 272+432*(30+32*v) := by
      intro hd
      have a : 32 ∣ 272+432*(30+32*v) := dvd_trans (by decide) hd
      omega
    rw [hv]
    exact (shallow_two hp v).mpr (low _ hv')
  · let v := k/81
    have hv : k=66+81*v := by dsimp [v]; omega
    have hv' : ¬2^27 ∣ 272+432*(105+128*v) := by
      intro hd
      have a : 128 ∣ 272+432*(105+128*v) := dvd_trans (by decide) hd
      omega
    rw [hv]
    exact (shallow_three hp v).mpr (low _ hv')

theorem first_anchor_of_h3 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (transport : ∀ t e u h w, CCoord t e u h w → Q P (532+864*t) →
      (Q P (2836+4608*t) ↔ A P h w))
    (lo : Low224 P) (mid : Low303 P)
    (small : ∀ t u w, CCoord t 1 u 3 w → ¬shallow (9+16*t) → A P 3 w) :
    ∀ n, Q P (ThreeSourceNormalForms.D 26 n) := by
  intro n
  let t := 1+4194304*n
  let u := 589+1528823808*n
  let w := 1325+3439853568*n
  obtain ⟨hd,hu,hw,up,uo,u3,wp,wo,w3⟩ := first_anchor_coordinate n
  have coords : CCoord t 1 u 3 w := by
    refine ⟨up, uo, u3, wp, wo, w3, by decide, ?_, ?_⟩
    · simpa only [pow_one] using hu
    · exact hw
  change ThreeSourceNormalForms.D 26 n = 2836+4608*t at hd
  rw [hd]
  have idx : 2836+4608*t=244+288*(9+16*t) := by ring
  by_cases h : shallow (9+16*t)
  · rw [idx]
    exact shallow_recovery hp mid _ h
  · have donor : Q P (532+864*t) := by
      have d : 532+864*t=244+288*(1+3*t) := by ring
      rw [d]
      by_cases sh : shallow (1+3*t)
      · exact shallow_recovery hp mid _ sh
      · have ht : ¬ (2:ℕ)^28 ∣ 56+72*(1+3*t) := by
          intro dvd
          have hh : 16 ∣ 56+72*(1+3*t) := dvd_trans (show 16 ∣ (2:ℕ)^28 by decide) dvd
          dsimp [t] at hh
          omega
        have hm : (1+3*t)%16≠9 := by dsimp [t]; omega
        exact lo (1+3*t) ht sh hm
    exact (transport t 1 u 3 w coords donor).mpr (small t u w coords h)

theorem clause32_iff_uniform26_and_small {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (transport : ∀ t e u h w, CCoord t e u h w → Q P (532+864*t) →
      (Q P (2836+4608*t) ↔ A P h w))
    (lo : Low224 P) (mid : Low303 P) :
    Clause32 P ↔ Uniform26 P ∧ SmallGrades P := by
  constructor
  · intro capped
    have small : SmallGrades P := by
      intro t e u h w hc sh low
      simpa only [Nat.min_eq_left (show h≤32 by omega)] using capped t e u h w hc sh
    have anchor := first_anchor_of_h3 hp transport lo mid (fun t u w c sh => small t 1 u 3 w c sh (by decide))
    refine ⟨?_,small⟩
    intro w wp wo wu
    obtain ⟨t,u,h,large,h3,_,up,uo,u3,base,relation,h27,h81⟩ :=
      large_coordinate w 32 wp wo wu
    have c : CCoord t 0 u h w :=
      ⟨up,uo,u3,wp,wo,wu,h3,by simpa only [pow_zero,one_mul] using base,relation⟩
    have nop : ¬shallow (9+16*t) := by
      rintro (a|b)
      · exact h27 a
      · exact h81 b
    have a32 := capped t 0 u h w c nop
    rw [Nat.min_eq_right large] at a32
    exact a32.trans (high_grades hp anchor 32 w (by decide)).symm
  · rintro ⟨uniform,small⟩
    intro t e u h w hc sh
    by_cases low : h<26
    · simpa only [Nat.min_eq_left (show h≤32 by omega)] using small t e u h w hc sh low
    · obtain ⟨_,_,_,wp,wo,wu,_,_,_⟩ := hc
      have high : 26 ≤ min h 32 := by omega
      exact (uniform w wp wo wu).trans (high_grades hp
        (first_anchor_of_h3 hp transport lo mid (fun t u w c sh => small t 1 u 3 w c sh (by decide))) (min h 32) w high)

#print axioms first_anchor_of_h3
#print axioms clause32_iff_uniform26_and_small
end CollatzConjecture.ThreePositiveGradeProjection

namespace CollatzConjecture.ThreePositiveGradeProjection
open private raw_grade from Collatz.Community.Ledger.TriplingFiniteHighScalingBasis
open private period_of_one from Collatz.Community.Ledger.TriplingSpectrumPhaseGaps
open private grade signed scale_ray minus_run lift_edge repeat_edge N halves from Collatz.Community.Ledger.TriplingBareNegativeOne48

abbrev Scale (P : ℕ → Prop) (j : ℕ) := TriplingFiniteHighScalingBasis.Scale P j

private theorem even_grade {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j w : ℕ) (odd : Odd w) :
    A P (2*(j+1)) w ↔ (P (3^j*w) ↔ P w) := by
  have run : P (3^j*w) ↔ P (1+2^(2*(j+1))*w) := raw_grade hp j w odd
  exact ⟨fun a => run.trans a.symm, fun a => a.symm.trans run⟩

theorem uniform26_iff_scale12 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    Uniform26 P ↔ Scale P 12 := by
  constructor
  · intro uni w wp wo wu
    exact (even_grade hp 12 w wo).mp
      (uni w wp (Nat.odd_iff.mp wo) (fun h => wu (Nat.dvd_iff_mod_eq_zero.mpr h)))
  · intro law w wp wo wu
    exact (even_grade hp 12 w (Nat.odd_iff.mpr wo)).mpr
      (law w wp (Nat.odd_iff.mpr wo) (fun bad => wu (Nat.dvd_iff_mod_eq_zero.mp bad)))

theorem scales_from_floor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (anchor : ∀ n, Q P (ThreeSourceNormalForms.D 26 n)) (law : Scale P 12) :
    ∀ j, 12≤j → Scale P j := by
  intro j hj w wp wo wu
  have a := law w wp wo wu
  have z := high_grades hp anchor (2*(j+1)) w (by omega)
  exact (even_grade hp j w wo).mp
    (((even_grade hp 12 w wo).mpr a).trans z)

set_option maxRecDepth 8000 in
private theorem negative_shift17 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (laws : ∀ j, 12≤j → Scale P j) (w : ℕ) (wp : 0<w) :
    N P 104 w ↔ N P 121 w := by
  have a := grade hp 74 30 w wp
  have b := grade hp 120 1 w wp
  have sa := scale_ray (j:=12) (P:=P) (fun u hu ho hn => (laws 12 le_rfl u hu ho hn).symm)
    (2^74*3^30) w wp (by decide) (by decide)
  have sb := scale_ray (j:=20) (P:=P) (fun u hu ho hn => (laws 20 (by decide) u hu ho hn).symm)
    (2^120*3) w wp (by decide) (by decide)
  have left := signed hp 74 38 (3^12) 37 1 (3^42*w) (Nat.mul_pos (pow_pos (by decide) _) wp)
    (by decide) (by decide) (by decide +kernel)
  have right := signed hp 120 59 (3^20) 37 1 (3^21*w) (Nat.mul_pos (pow_pos (by decide) _) wp)
    (by decide) (by decide) (by decide +kernel)
  simp only [N] at a b ⊢
  norm_num1 at a b sa sb left right ⊢
  simp only [← Nat.mul_assoc] at left right
  exact (a.symm.trans (sa.trans left)).trans (b.symm.trans (sb.trans right)).symm

private def tritIndex (r : ℕ) (hr : r<4782969) (_hu : r%3≠0) : Fin 3188646 :=
  ⟨2*(r/3)+(r%3-1), by omega⟩

private theorem tritIndex_inj {r s : ℕ} {hr : r<4782969} {hs : s<4782969}
    {hu : r%3≠0} {hv : s%3≠0}
    (eq : tritIndex r hr hu = tritIndex s hs hv) : r=s := by
  have z := congrArg Fin.val eq
  change 2*(r/3)+(r%3-1)=2*(s/3)+(s%3-1) at z
  omega

private theorem lift17_phase (x : ℕ) (xu : x%3≠0) :
    ∃ i, 2^(17*i)*x ≡ 1594324 [MOD 4782969] := by
  have cp (i : ℕ) : Nat.Coprime 3 (2^(17*i)*x) :=
    ((by decide : Nat.Coprime 3 2).pow_right _).mul_right (three_coprime xu)
  have u (i : ℕ) : ((2^(17*i)*x)%4782969)%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 4782969)]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp (cp i)
      (Nat.dvd_iff_mod_eq_zero.mpr h)
  let f : Fin 3188646 → Fin 3188646 := fun i =>
    tritIndex ((2^(17*i.val)*x)%4782969) (Nat.mod_lt _ (by decide)) (u i.val)
  have sep (i j : Fin 3188646) (lt : i.val<j.val)
      (same : 2^(17*i.val)*x ≡ 2^(17*j.val)*x [MOD 4782969]) : False := by
    have z : (2^(17*i.val)*x)*1 ≡ (2^(17*i.val)*x)*2^(17*(j.val-i.val)) [MOD 4782969] := by
      rw [mul_one, show (2^(17*i.val)*x)*2^(17*(j.val-i.val))=2^(17*j.val)*x by
        rw [mul_right_comm,←pow_add,←Nat.mul_add,Nat.add_sub_of_le lt.le]]
      exact same
    have q : 1 ≡ 2^(17*(j.val-i.val)) [MOD 3^14] :=
      Nat.ModEq.cancel_left_of_coprime ((cp i.val).pow_left 14) z
    have p : 3188646 ∣ 17*(j.val-i.val) := period_of_one (by decide : 0<14) q.symm
    have d := (by decide : Nat.Coprime 3188646 17).dvd_of_dvd_mul_left p
    have b := Nat.le_of_dvd (by omega : 0<j.val-i.val) d
    omega
  have inj : Function.Injective f := by
    intro i j h
    have z : 2^(17*i.val)*x ≡ 2^(17*j.val)*x [MOD 4782969] := tritIndex_inj h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with ij | eq | ji
    · exact False.elim (sep i j ij z)
    · exact eq
    · exact False.elim (sep j i ji z.symm)
  obtain ⟨i,hi⟩ := Finite.injective_iff_surjective.mp inj
    (tritIndex 1594324 (by decide) (by decide))
  have eq := tritIndex_inj hi
  exact ⟨i.val, by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1594324<4782969)] using eq⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem negative_high_unit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (laws : ∀ j, 12≤j → Scale P j) (G u : ℕ) (hG : 104≤G) (up : 0<u) (uu : u%3≠0) :
    P (3^G*u-1) ↔ P u := by
  have cop := ((by decide : Nat.Coprime 3 2).pow_right G).mul_right (three_coprime uu)
  have unit : (2^G*u)%3≠0 := fun h =>
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp cop
      (Nat.dvd_iff_mod_eq_zero.mpr h)
  obtain ⟨r,phase⟩ := lift17_phase (2^G*u) unit
  let L := G+17*r
  have hphase : 2^L*u ≡ 1594324 [MOD 4782969] := by
    dsimp only [L]
    rw [pow_add,mul_comm (2^G),mul_assoc]
    exact phase
  have Lp : 1≤L := by dsimp [L]; omega
  have large : 1594324≤2^L*u := by
    have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 21≤L by dsimp [L]; omega)
    have m := Nat.le_mul_of_pos_right (2^L) up
    norm_num at p
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' large).mp hphase.symm
  let v := 1+3*k
  have lift : 2^L*u = 1+3^13*v := by dsimp [v]; norm_num1; omega
  let a := L-1
  have ha : L=a+1 := (Nat.sub_add_cancel Lp).symm
  have even_src : 2^L*u=2*(2^a*u) := calc
    2^L*u = 2^(a+1)*u := congrArg (fun q => 2^q*u) ha
    _ = 2*(2^a*u) := by rw [pow_succ]; ring
  have vo : Odd v := odd_before_double (2^a*u) v (3^13) (by decide) (even_src.symm.trans lift)
  have vp : 0<v := Nat.zero_lt_one.trans_le (Nat.le_add_right 1 (3*k))
  have vu : ¬3∣v := unit_one_three k
  have od : Odd ((3:ℕ)^12*v) := ((by decide : Odd (3:ℕ)).pow).mul vo
  have arc : shortcutStep (3^12*v)=2^a*u := by
    rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr od)]
    have eq : 3*(3^12*v)+1=2*(2^a*u) := by
      rw [←even_src,lift]; ring
    rw [eq, Nat.mul_div_cancel_left _ (by decide)]
  have normal : P (3^L*u-1) ↔ P u := by
    have z : 2^L*u-1=3^13*v := by rw [lift,Nat.add_sub_cancel_left]
    have path := (minus_run hp L u up).symm
    rw [z] at path
    have change_scale : P (3^13*v) ↔ P (3^12*v) :=
      (laws 13 (by decide) v vp vo vu).trans (laws 12 le_rfl v vp vo vu).symm
    have next : P (3^12*v) ↔ P (2^a*u) := by
      have z' := hp (3^12*v)
      rwa [arc] at z'
    exact path.trans (change_scale.trans (next.trans (halves hp a u)))
  have step (g : ℕ) (hg : 104≤g) : N P g u ↔ N P (g+17) u :=
    lift_edge (B:=104) (d:=17) (negative_shift17 hp laws) g u hg up
  exact (repeat_edge (A:=fun g => N P g u) step G r hG).trans normal

theorem large_valuation_paid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (laws : ∀ j, 12≤j → Scale P j) (t e u h w : ℕ) (coord : CCoord t e u h w)
    (he : 103≤e) : A P h w := by
  obtain ⟨up,_,uu,wp,_,_,h3,_,eq⟩ := coord
  let y := 3^(e+1)*u
  have yp : 0<y := by dsimp [y]; positivity
  have low : 2^(h-1)*w=y-1 := by dsimp [y]; omega
  have a : P w ↔ P (y-1) := (halves hp (h-1) w).symm.trans (by rw [low])
  have hi : 1+2^h*w=2*y-1 := by
    conv_lhs => rw [show h=(h-1)+1 by omega,pow_succ]
    have ident : 2^(h-1)*2*w=2*(2^(h-1)*w) := by ring
    rw [ident,low]
    omega
  have b : P (1+2^h*w) ↔ P (3^(e+2)*u-1) := by
    rw [hi]
    have z := minus_run hp 1 y yp
    dsimp only [y] at z
    simpa only [pow_one, pow_succ' (3:ℕ) (e+1), Nat.mul_assoc] using z
  exact a.trans ((negative_high_unit hp laws (e+1) u (by omega) up uu).trans
    ((negative_high_unit hp laws (e+2) u (by omega) up uu).symm.trans b.symm))


def RemainingLow (P : ℕ → Prop) : Prop :=
  ∀ t e u h w, CCoord t e u h w → ¬shallow (9+16*t) → h<26 → e<103 → A P h w

theorem clause32_iff_scale12_and_low {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (transport : ∀ t e u h w, CCoord t e u h w → Q P (532+864*t) →
      (Q P (2836+4608*t) ↔ A P h w))
    (lo : Low224 P) (mid : Low303 P) :
    Clause32 P ↔ Scale P 12 ∧ RemainingLow P := by
  rw [clause32_iff_uniform26_and_small hp transport lo mid,uniform26_iff_scale12 hp]
  constructor
  · rintro ⟨law,small⟩
    exact ⟨law,fun t e u h w coord sh low _ => small t e u h w coord sh low⟩
  · rintro ⟨law,low⟩
    refine ⟨law,?_⟩
    have anchor := first_anchor_of_h3 hp transport lo mid
      (fun t u w c sh => low t 1 u 3 w c sh (by decide) (by decide))
    have laws := scales_from_floor hp anchor law
    intro t e u h w coord sh low_h
    by_cases low_e : e<103
    · exact low t e u h w coord sh low_h low_e
    · exact large_valuation_paid hp laws t e u h w coord (by omega)

set_option maxRecDepth 4000 in
theorem discarded_witness :
    ∃ t u w, CCoord t 103 u 3 w ∧ ¬shallow (9+16*t) := by
  refine ⟨2459110008824634249555848732224215,176773,
    1844872817065286740181493951664177927097235472980326153,?_⟩
  unfold CCoord shallow
  decide +kernel

#print axioms clause32_iff_scale12_and_low
#print axioms discarded_witness

#print axioms negative_high_unit
#print axioms large_valuation_paid
end CollatzConjecture.ThreePositiveGradeProjection

namespace CollatzConjecture.ThreePositiveGradeProjection

def RefinedValuationResidual (P : ℕ → Prop) : Prop :=
  Low224 P ∧ Low303 P ∧ Low314 P ∧ Scale P 12 ∧ RemainingLow P

theorem positive_iff_refined_valuation {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ThreeHeightSixPositiveResidual.PositiveDefectResidual P ↔ RefinedValuationResidual P := by
  change (Low224 P ∧ Low303 P ∧ Low314 P ∧ Clause32 P) ↔ RefinedValuationResidual P
  constructor
  · rintro ⟨low,mid,last,capped⟩
    exact ⟨low,mid,last,(clause32_iff_scale12_and_low hp
      (ThreeHeightSixPositiveResidual.transport hp) low mid).mp capped⟩
  · rintro ⟨low,mid,last,rest⟩
    exact ⟨low,mid,last,(clause32_iff_scale12_and_low hp
      (ThreeHeightSixPositiveResidual.transport hp) low mid).mpr rest⟩

theorem collatz_iff_refined_valuation :
    (∀ n, 0 < n → ReachesOne n) ↔ RefinedValuationResidual ReachesOne := by
  apply ThreeHeightSixPositiveResidual.collatz_iff_positive.trans
  apply positive_iff_refined_valuation
  intro n
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

#print axioms positive_iff_refined_valuation
#print axioms collatz_iff_refined_valuation
end CollatzConjecture.ThreePositiveGradeProjection
