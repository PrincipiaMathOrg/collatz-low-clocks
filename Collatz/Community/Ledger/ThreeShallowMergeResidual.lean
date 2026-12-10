import Collatz.Community.Ledger.ThreeGlobalResidual

/-! # A smaller residual for the three bottom rows

Ryanhe's two shallow ordinary correspondences and Anton's height-six merger
remove three specified subsets of the 224 comparison domain. The four gates
for high 224 parents are supplied before induction on the 224 index. The
final equivalences use Michael Cole's source forms and Joshua Alsalihi's
global residual. The anchor argument is the composition in n-9ce97fd36f.
-/

namespace CollatzConjecture.ThreeShallowMergeResidual

def Merge (t : ℕ) : Prop :=
  ∃ e m : ℕ, 0 < m ∧ m % 2 = 1 ∧ 1347 + 2187*t = 2^e*m ∧ (3^e*m) % 4 = 3

def Deleted224 (k : ℕ) : Prop :=
  (∃ t : ℕ, k = 9 + 16*t ∧ Merge t) ∨ k % 27 = 25 ∨ k % 81 = 66

private abbrev Q (P : ℕ → Prop) (B : ℕ) := P B ↔ P (9*B-1)

def RefinedResidualQ (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2^28 ∣ 56 + 72*k → ¬ Deleted224 k →
    (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1))) ∧
  (∀ i, ¬ 2^27 ∣ 272 + 432*i → (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1))) ∧
  (∀ h, ¬ 2^26 ∣ 46 + 162*h → (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)))

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem iterate_label (m b : ℕ) : P b ↔ P (shortcutStep^[m] b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp b).trans (ih _)

private abbrev Clock (m b A d B : ℕ) : Prop :=
  2^m ∣ A ∧ shortcutStep^[m] b = d ∧ shortcutSlope m b * (A/2^m) = B

private theorem run (m b A d B : ℕ) (clock : Clock m b A d B) (t : ℕ) :
    P (b + A*t) ↔ P (d + B*t) := by
  obtain ⟨divides, hit, slope⟩ := clock
  have walk := iterate_label hp m (b + 2^m*((A/2^m)*t))
  rw [shortcutIterate_add_pow, hit] at walk
  have source : 2^m*((A/2^m)*t) = A*t := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' divides]
  have target : shortcutSlope m b*((A/2^m)*t) = B*t := by rw [← Nat.mul_assoc,slope]
  rwa [source,target] at walk

private theorem shallow_two (u : ℕ) :
    Q P (244+288*(25+27*u)) ↔ Q P (91+144*(30+32*u)) := by
  have bl := run hp 3 7444 7776 2792 2916 (by decide +kernel) u
  have cl := run hp 7 4411 4608 2792 2916 (by decide +kernel) u
  have bu := run hp 4 66995 69984 37685 39366 (by decide +kernel) u
  have cu := run hp 8 39698 41472 37685 39366 (by decide +kernel) u
  unfold Q
  rw [show 244+288*(25+27*u)=7444+7776*u by ring,
      show 91+144*(30+32*u)=4411+4608*u by ring,
      show 9*(7444+7776*u)-1=66995+69984*u by omega,
      show 9*(4411+4608*u)-1=39698+41472*u by omega,
      bl.trans cl.symm,bu.trans cu.symm]

private theorem shallow_three (u : ℕ) :
    Q P (244+288*(66+81*u)) ↔ Q P (91+144*(105+128*u)) := by
  have bl := run hp 3 19252 23328 7220 8748 (by decide +kernel) u
  have cl := run hp 9 15211 18432 7220 8748 (by decide +kernel) u
  have bu := run hp 4 173267 209952 97463 118098 (by decide +kernel) u
  have cu := run hp 10 136898 165888 97463 118098 (by decide +kernel) u
  unfold Q
  rw [show 244+288*(66+81*u)=19252+23328*u by ring,
      show 91+144*(105+128*u)=15211+18432*u by ring,
      show 9*(19252+23328*u)-1=173267+209952*u by omega,
      show 9*(15211+18432*u)-1=136898+165888*u by omega,
      bl.trans cl.symm,bu.trans cu.symm]

private theorem retained_two (res : RefinedResidualQ P) (k : ℕ) (hk : k%27=25) :
    Q P (244+288*k) := by
  let u := k/27
  have form : k=25+27*u := by have z := Nat.mod_add_div k 27; rwa [hk,eq_comm] at z
  have low : ¬ 2^27 ∣ 272+432*(30+32*u) := by
    intro d
    have bad : 32 ∣ 272+432*(30+32*u) := dvd_trans (by decide) d
    omega
  rw [form]
  exact (shallow_two hp u).mpr (res.2.1 _ low)

private theorem retained_three (res : RefinedResidualQ P) (k : ℕ) (hk : k%81=66) :
    Q P (244+288*k) := by
  let u := k/81
  have form : k=66+81*u := by have z := Nat.mod_add_div k 81; rwa [hk,eq_comm] at z
  have low : ¬ 2^27 ∣ 272+432*(105+128*u) := by
    intro d
    have bad : 128 ∣ 272+432*(105+128*u) := dvd_trans (by decide) d
    omega
  rw [form]
  exact (shallow_three hp u).mpr (res.2.1 _ low)

private theorem minus_run (e m : ℕ) (hm : 0 < m) :
    P (2^e*m-1) ↔ P (3^e*m-1) := by
  induction e generalizing m with
  | zero => simp
  | succ e ih =>
    have pos : 0 < 2^e*m := Nat.mul_pos (pow_pos (by decide) _) hm
    have step : shortcutStep (2*(2^e*m)-1)=3*(2^e*m)-1 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have walk := hp (2*(2^e*m)-1)
    rw [step,show 3*(2^e*m)=2^e*(3*m) by ring] at walk
    rw [show 2^(e+1)*m=2*(2^e*m) by rw [pow_succ]; ring,
        show 3^(e+1)*m=3^e*(3*m) by rw [pow_succ]; ring]
    exact walk.trans (ih _ (by omega))

private theorem crest_finish (s : ℕ) (hs : s%4=3) : P (s-1) ↔ P (3*s-1) := by
  let q := s/4
  have form : s=3+4*q := by have z := Nat.mod_add_div s 4; rwa [hs,eq_comm] at z
  have left := run hp 2 2 4 2 3 (by decide +kernel) q
  have right := run hp 2 8 12 2 3 (by decide +kernel) q
  rw [show s-1=2+4*q by omega,show 3*s-1=8+12*q by omega]
  exact left.trans right.symm

private theorem crest (e m : ℕ) (hm : 0 < m) (hs : (3^e*m)%4=3) :
    P (2^e*m-1) ↔ P (3*(2^e*m)-1) := by
  have lower := minus_run hp e m hm
  have upper := minus_run hp e (3*m) (by omega)
  rw [show 2^e*(3*m)=3*(2^e*m) by ring,show 3^e*(3*m)=3*(3^e*m) by ring] at upper
  exact lower.trans ((crest_finish hp _ hs).trans upper.symm)

/-- Both original endpoint labels merge with those of the smaller 224 parent. -/
private theorem merge_pair (t : ℕ) (merge : Merge t) :
    Q P (244+288*(9+16*t)) ↔ Q P (244+288*(1+3*t)) := by
  obtain ⟨e,m,hm,_,factor,last⟩ := merge
  have middle := crest hp e m hm last
  rw [show 2^e*m-1=1346+2187*t by omega,
      show 3*(2^e*m)-1=4040+6561*t by omega] at middle
  have lower := run hp 4 2836 4608 532 864 (by decide +kernel) t
  have upperB := run hp 9 25523 41472 1346 2187 (by decide +kernel) t
  have upperC := run hp 5 4787 7776 4040 6561 (by decide +kernel) t
  unfold Q
  rw [show 244+288*(9+16*t)=2836+4608*t by ring,
      show 244+288*(1+3*t)=532+864*t by ring,
      show 9*(2836+4608*t)-1=25523+41472*t by omega,
      show 9*(532+864*t)-1=4787+7776*t by omega,
      lower,upperB.trans (middle.trans upperC.symm)]

omit hp in
private theorem avoids_merge (t : ℕ) (ht : t%8=1) : ¬ Merge t := by
  rintro ⟨e,m,_,odd,factor,last⟩
  have tr : t=1+8*(t/8) := by have z := Nat.mod_add_div t 8; rwa [ht,eq_comm] at z
  have value : 1347+2187*t=6+8*(441+2187*(t/8)) := by omega
  cases e with
  | zero => norm_num1 at factor; omega
  | succ e =>
    cases e with
    | zero => norm_num1 at factor last; omega
    | succ e =>
      have mult : 2^(e+1+1)*m=4*(2^e*m) := by rw [pow_succ,pow_succ]; ring
      rw [mult] at factor
      omega

private theorem anchor_param (res : RefinedResidualQ P) (t : ℕ) (ht : t%8=1) :
    Q P (244+288*(9+16*t)) := by
  let k := 9+16*t
  by_cases h2 : k%27=25
  · exact retained_two hp res k h2
  by_cases h3 : k%81=66
  · exact retained_three hp res k h3
  have low : ¬ 2^28 ∣ 56+72*k := by
    intro d
    have bad : 128 ∣ 56+72*k := dvd_trans (by decide) d
    dsimp only [k] at bad
    omega
  have keep : ¬ Deleted224 k := by
    rintro (⟨v,kv,merge⟩ | h | h)
    · have vt : v=t := by dsimp only [k] at kv; omega
      exact avoids_merge t ht (vt ▸ merge)
    · exact h2 h
    · exact h3 h
  exact res.1 k low keep

private abbrev anchorParent (G n : ℕ) :=
  7444+2^(31+G%2)*3^((G-22-G%2)/2)*n

private theorem anchors (res : RefinedResidualQ P) (G n : ℕ) (lo : 26 ≤ G) (hi : G ≤ 29) :
    Q P (anchorParent G n) := by
  have atGrade (c a : ℕ) (hc : c=36864*a) : Q P (7444+c*n) := by
    have gate := anchor_param hp res (1+8*(a*n)) (by omega)
    have eq : 244+288*(9+16*(1+8*(a*n)))=7444+c*n := by rw [hc]; ring
    rwa [eq] at gate
  interval_cases G
  · exact atGrade _ (2^19) (by decide)
  · exact atGrade _ (2^20) (by decide)
  · exact atGrade _ (3*2^19) (by decide)
  · exact atGrade _ (3*2^20) (by decide)

/-- The high-224 implication is supplied by the canonical grade ladder below. -/
private theorem restore224 (res : RefinedResidualQ P)
    (ladder : ∀ k n, 56+72*k=2^28*n →
      (∀ G, 26 ≤ G → G < 30 → Q P (anchorParent G n)) → Q P (244+288*k))
    (k : ℕ) : Q P (244+288*k) := by
  have high (u : ℕ) (hh : 2^28 ∣ 56+72*u) : Q P (244+288*u) := by
    obtain ⟨n,hn⟩ := hh
    exact ladder u n hn (fun G lo hi => anchors hp res G n lo (by omega))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hh : 2^28 ∣ 56+72*k
    · exact high k hh
    by_cases keep : ¬ Deleted224 k
    · exact res.1 k hh keep
    have deleted : Deleted224 k := Classical.byContradiction keep
    rcases deleted with ⟨t,kt,merge⟩ | h2 | h3
    · rw [kt]
      exact (merge_pair hp t merge).mpr (ih (1+3*t) (by omega))
    · exact retained_two hp res k h2
    · exact retained_three hp res k h3

/- The canonical Three criterion supplies the inherited high-parent implication. -/

private theorem old_of_refined (res : RefinedResidualQ P) : ThreeGlobalResidual.ResidualQ P := by
  have ladder (k n : ℕ) (shape : 56+72*k=2^28*n)
      (gates : ∀ G, 26 ≤ G → G < 30 → Q P (anchorParent G n)) : Q P (244+288*k) :=
    ThreeSourceNormalForms.q224_of_ladders hp k 28 n (by decide) shape gates
  exact ⟨fun k _ => restore224 hp res ladder k,res.2⟩

/-- All three bottom comparisons are equivalent to the restricted family. -/
theorem allBottom_iff_refined : ThreeGlobalResidual.AllBottomQ P ↔ RefinedResidualQ P := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all.1 k,fun i _ => all.2.1 i,fun h _ => all.2.2 h⟩
  · intro res
    exact (ThreeGlobalResidual.global_residual hp).mpr (old_of_refined hp res)

omit hp in
/-- Collatz is equivalent to the remaining universal comparisons. -/
theorem collatz_iff_refined : (∀ n, 0 < n → ReachesOne n) ↔ RefinedResidualQ ReachesOne := by
  have invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact ThreeGlobalResidual.collatz_iff_residual.trans
    ((ThreeGlobalResidual.global_residual invariant).symm.trans (allBottom_iff_refined invariant))

#print axioms allBottom_iff_refined
#print axioms collatz_iff_refined

end CollatzConjecture.ThreeShallowMergeResidual
