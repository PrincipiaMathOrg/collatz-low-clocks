import Collatz.Community.Ledger.OddRunThirdVisitor
import Collatz.Community.Ledger.TriplingTwentyOneVisitor

/-! The 21-step visitor after an odd run and a single even step.
The CRT progression consists of genuine mixed candidates outside the earlier
third-visitor cover. The travel times remain variable. -/

namespace CollatzConjecture.OddRunHalvingVisitor
open Function
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open private odd_tower from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private solve_mul from Collatz.Community.Ledger.TriplingFixedHeightSparse

private theorem source_positive {s r u w : ℕ} (wp : 0<w)
    (run : 3^s*u+1 = 2^(r+22)*w) : 0<u := by
  have power : (2:ℕ)^1≤2^(r+22) := Nat.pow_le_pow_right (by decide) (by omega)
  have two : 2≤2^(r+22)*w := power.trans (Nat.le_mul_of_pos_right _ wp)
  by_contra! hu
  have zero : u=0 := by omega
  norm_num [zero] at run
  omega

/-- Follow the initial odd run and then take exactly one halving. -/
theorem oddRunHalving_entry (s r u w : ℕ) (wp : 0<w)
    (run : 3^s*u+1 = 2^(r+22)*w) :
    shortcutStep^[s+1] (2^s*u-1) = 2^(r+21)*w-1 := by
  have factored : (2:ℕ)^(r+22)*w = 2*(2^(r+21)*w) := by
    rw [show r+22=(r+21)+1 by omega, pow_succ]
    ring
  have end_run : 3^s*u-1 = 2*(2^(r+21)*w-1) := by
    rw [factored] at run
    omega
  rw [show s+1=1+s by omega, iterate_add_apply,
    odd_tower s u (source_positive wp run), end_run]
  change shortcutStep (2*(2^(r+21)*w-1)) = _
  rw [shortcutStep, ite_eq_left (show Even (2*(2^(r+21)*w-1)) by
    exact ⟨2^(r+21)*w-1,by omega⟩)]
  omega

/-- Both paths reach the same point through the checked 104-step tail. -/
theorem oddRunHalving_clock (s r u w t : ℕ) (wp : 0<w)
    (run : 3^s*u+1 = 2^(r+22)*w) (phase : 3^r*w = 8571+2^104*t) :
    shortcutStep^[104+(r+21)+(s+1)] (2^s*u-1) =
      shortcutStep^[104+r] (2^r*w-1) := by
  rw [iterate_add_apply, oddRunHalving_entry s r u w wp run, iterate_add_apply,
    odd_tower (r+21) w wp, iterate_add_apply, odd_tower r w wp]
  rw [pow_add (3:ℕ) r 21, show 3^r*3^21*w=3^21*(3^r*w) by ring, phase]
  exact TwentyOneVisitor.tail t

private theorem ratio_table : ∀ j : Fin 38, (3:ℕ)^j.val+2≤2^(j.val+22) := by
  decide +kernel

/-- The merged orbit starts at a strictly smaller positive input. -/
theorem oddRunHalving_meetsSmaller (s r u w t : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 37)
    (wp : 0<w) (run : 3^s*u+1 = 2^(r+22)*w) (phase : 3^r*w = 8571+2^104*t) :
    MeetsSmaller (2^s*u-1) := by
  have up := source_positive wp run
  have size : (2:ℕ)^r*w < 2^s*u := by
    have scaled : (2:ℕ)^22*(2^r*w)<2^22*(2^s*u) := by
      calc
        _ = 2^(r+22)*w := by rw [pow_add]; ring
        _ = 3^s*u+1 := run.symm
        _ < (3^s+2)*u := by rw [add_mul]; omega
        _ ≤ 2^(s+22)*u := Nat.mul_le_mul_right _ (ratio_table ⟨s,by omega⟩)
        _ = _ := by rw [pow_add]; ring
    by_contra! lower
    exact (not_le_of_gt scaled) (Nat.mul_le_mul_left _ lower)
  have pos : 1<2^r*w := by
    by_cases zero : r=0
    · subst r
      norm_num at phase ⊢
      omega
    · exact (Nat.one_lt_two_pow zero).trans_le (Nat.le_mul_of_pos_right _ wp)
  have clock := oddRunHalving_clock s r u w t wp run phase
  obtain ⟨i,left⟩ := exists_collatzIterate_eq_shortcutIterate (104+(r+21)+(s+1)) (2^s*u-1)
  obtain ⟨j,right⟩ := exists_collatzIterate_eq_shortcutIterate (104+r) (2^r*w-1)
  exact ⟨2^r*w-1,i,j,by omega,by omega,left.trans (clock.trans right.symm)⟩

private theorem representative_candidate : MixedShortcutCandidate 8140015 := by
  unfold MixedShortcutCandidate MixedResidueCandidate HasShortShortcutDescent
  decide +kernel

private theorem candidate_of_mod {n : ℕ} (h : n ≡ 8140015 [MOD 8957952]) :
    MixedShortcutCandidate n := by
  have mods (m : ℕ) (d : m ∣ 8957952) : n%m=8140015%m := h.of_dvd d
  obtain ⟨basic,short,rest⟩ := representative_candidate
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

private theorem outside_third {n : ℕ} (h : n%4096=1263) :
    ¬ OddRunThirdVisitor.Covered n := by
  rintro ⟨s,v,t,vp,_,phase,source⟩
  have succ_eq : n+1=2^(s+3)*v := by
    rw [source, Nat.sub_add_cancel (Nat.mul_pos (by positivity) vp)]
  have s_le : s≤1 := by
    by_contra! tooBig
    have dvd : (32:ℕ) ∣ n+1 := by
      rw [succ_eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 5 ≤ s+3 by omega)) _
    have nmod : n ≡ 1263 [MOD 4096] := h
    have shifted := nmod.add_right 1
    have fine : n+1 ≡ 1264 [MOD 32] := shifted.of_dvd (by decide)
    have contrary : (1264:ℕ) ≡ 0 [MOD 32] :=
      fine.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd)
    exact (by decide : ¬ (1264:ℕ) ≡ 0 [MOD 32]) contrary
  have decomp := Nat.mod_add_div n 4096
  rw [h] at decomp
  interval_cases s <;> norm_num at succ_eq phase <;> omega

private theorem phase_seed (r : ℕ) : ∃ a : ℕ, 0<a ∧
    3^r*a ≡ 8571 [MOD 2^104] ∧ 2^(r+22)*a ≡ 110728 [MOD 177147] := by
  obtain ⟨x,hx⟩ := solve_mul ((by decide : Nat.Coprime 3 (2^104)).pow_left r) 8571
  obtain ⟨y,hy⟩ := solve_mul ((by decide : Nat.Coprime 2 177147).pow_left (r+22)) 110728
  let co : Nat.Coprime (2^104) 177147 := by decide
  let c := Nat.chineseRemainder co x y
  let M := (2:ℕ)^104*177147
  let a := c.val+M
  have Mp : 0<M := by norm_num [M]
  have con : a ≡ c.val [MOD M] := by
    change (c.val+M)%M=c.val%M
    simp
  have ap : 0<a := Nat.add_pos_right _ Mp
  refine ⟨a,ap,?_,?_⟩
  · have dvd : (2:ℕ)^104 ∣ M := ⟨177147,rfl⟩
    have dy : a ≡ x [MOD 2^104] := (con.of_dvd dvd).trans c.prop.1
    exact (dy.mul_left (3^r)).trans hx
  · have dvd : 177147 ∣ M := ⟨2^104,by dsimp only [M]; ring⟩
    exact (((con.of_dvd dvd).trans c.prop.2).mul_left (2^(r+22))).trans hy

private theorem dyadic_lift (v : ℕ) (shape : v=79+256*(v/256)) :
    (16*v-1) ≡ 1263 [MOD 4096] := by
  have rep : 16*v-1=1263+4096*(v/256) := by omega
  rw [rep]
  simp [Nat.ModEq]

private theorem ternary_lift (e : ℕ) :
    (16*(1367+2187*e)-1) ≡ 1 [MOD 2187] := by
  have rep : 16*(1367+2187*e)-1=1+2187*(10+16*e) := by omega
  rw [rep]
  simp [Nat.ModEq]

/-- For every r, a whole progression survives the earlier filters and
realizes the required two phase identities with four initial odd steps. -/
theorem removed_progression (r : ℕ) : ∃ b : ℕ, 0<b ∧ ∀ k : ℕ,
    let n := b+2^(r+130)*2187*k
    MixedShortcutCandidate n ∧ ¬OddRunThirdVisitor.Covered n ∧ n%16=15 ∧
      ∃ u w t : ℕ, n=16*u-1 ∧ 0<w ∧ 81*u+1=2^(r+22)*w ∧ 3^r*w=8571+2^104*t := by
  obtain ⟨a,ap,hphase,hprice⟩ := phase_seed r
  let D := (2:ℕ)^(r+22)
  let M := (2:ℕ)^104*177147
  let Q := (2:ℕ)^(r+126)*2187
  let e := (D*a)/177147
  let u := 1367+2187*e
  have repr : D*a = 81*u+1 := by
    have step := Nat.mod_add_div (D*a) 177147
    rw [show D*a%177147=110728 from hprice] at step
    dsimp only [u,e]
    omega
  have stride : D*M=81*Q := by
    dsimp only [D,M,Q]
    rw [show r+126=r+22+104 by omega, pow_add (2:ℕ) (r+22) 104]
    ring
  have physical_stride : 16*Q=2^(r+130)*2187 := by
    dsimp only [Q]
    rw [show r+130=r+126+4 by omega, pow_add (2:ℕ) (r+126) 4]
    ring
  let b := 16*u-1
  refine ⟨b,by dsimp only [b,u]; omega,?_⟩
  intro k
  let n := b+2^(r+130)*2187*k
  let v := u+Q*k
  let w := a+M*k
  have wp : 0<w := Nat.add_pos_left ap _
  have hrun : 81*v+1=D*w := by
    dsimp only [v,w]
    calc
      _ = (81*u+1)+(81*Q)*k := by ring
      _ = _ := by rw [← repr, ← stride]; ring
  have shape : n=16*v-1 := by
    change b+2^(r+130)*2187*k=16*(u+Q*k)-1
    rw [← physical_stride, Nat.mul_add]
    have up : 0<u := by dsimp only [u]; omega
    have regroup : 16*Q*k=16*(Q*k) := by ring
    rw [regroup]
    dsimp only [b]
    omega
  have div : 256 ∣ 81*v+1 := by
    rw [hrun]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 8≤r+22 by omega)) _
  have lin : 81*v+1 ≡ 81*79+1 [MOD 256] :=
    (Nat.modEq_zero_iff_dvd.mpr div).trans (by decide)
  have vmod : v ≡ 79 [MOD 256] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256 81 = 1)
      (Nat.ModEq.add_right_cancel' 1 lin)
  have vdecomp : v=79+256*(v/256) := by
    have z := Nat.mod_add_div v 256
    rw [show v%256=79 from vmod] at z
    exact z.symm
  have dy : n ≡ 1263 [MOD 4096] := by
    rw [shape]
    exact dyadic_lift v vdecomp
  have ter : n ≡ 1 [MOD 2187] := by
    let e' := e+2^(r+126)*k
    have vshape : v=1367+2187*e' := by dsimp only [v,u,Q,e']; ring
    rw [shape,vshape]
    exact ternary_lift e'
  have both : n ≡ 8140015 [MOD 8957952] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 2187)).mp
      ⟨dy.trans (by decide),ter.trans (by decide)⟩
  have low : n%16=15 := dy.of_dvd (by decide : 16 ∣ 4096)
  have wc : w ≡ a [MOD M] := by
    change (a+M*k)%M=a%M
    simp
  have phase : 3^r*w%2^104=8571 :=
    ((wc.of_dvd ⟨177147,rfl⟩).mul_left (3^r)).trans hphase
  have newphase := Nat.mod_add_div (3^r*w) (2^104)
  rw [phase] at newphase
  exact ⟨candidate_of_mod both,outside_third dy,low,v,w,_,shape,wp,hrun,newphase.symm⟩


/-- Removing the earlier cover still leaves a whole progression whose
members now merge with smaller positive starts. -/
theorem progression_meetsSmaller (r : ℕ) : ∃ b : ℕ, 0<b ∧ ∀ k : ℕ,
    let n := b+2^(r+130)*2187*k
    MixedShortcutCandidate n ∧ ¬OddRunThirdVisitor.Covered n ∧ MeetsSmaller n := by
  obtain ⟨b,bp,all⟩ := removed_progression r
  refine ⟨b,bp,?_⟩
  intro k
  let n := b+2^(r+130)*2187*k
  have hit := all k
  change MixedShortcutCandidate n ∧ ¬OddRunThirdVisitor.Covered n ∧ n%16=15 ∧
    ∃ u w t : ℕ, n=16*u-1 ∧ 0<w ∧ 81*u+1=2^(r+22)*w ∧ 3^r*w=8571+2^104*t at hit
  obtain ⟨candidate,remaining,_,u,w,t,shape,wp,run,phase⟩ := hit
  change MixedShortcutCandidate n ∧ ¬OddRunThirdVisitor.Covered n ∧ MeetsSmaller n
  refine ⟨candidate,remaining,?_⟩
  rw [shape]
  exact oddRunHalving_meetsSmaller 4 r u w t (by decide) (by decide) wp run phase

#print axioms oddRunHalving_entry
#print axioms oddRunHalving_clock
#print axioms oddRunHalving_meetsSmaller
#print axioms removed_progression
#print axioms progression_meetsSmaller

end CollatzConjecture.OddRunHalvingVisitor
