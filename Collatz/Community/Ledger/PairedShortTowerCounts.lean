import Collatz.Community.Ledger.ShortTowerClockPopulation

/-!
# Joint populations of the six- and seven-step tower charts

On a canonical nonfree cofactor ray the two heads occupy different
residues modulo eight. Each successive clock contributes two representatives
of the six-step chart and one of the seven-step chart per joint period.
The remaining clocks change a complete dyadic block count by at most six,
giving density 3/64 even over intervals with varying starting points.
-/
namespace CollatzConjecture.PairedShortTowerCounts

open Finset ShortTowerClockPopulation

abbrev crest (g W j : ℕ) : ℕ := 3^g*(W+12*j)

/-- The seven-step affine chart with its physical terminal phase. -/
def Seven (c n : ℕ) : Prop :=
  ∃ v : ℕ, 0<v ∧ 9*c+43=2^(n+7)*v ∧ 3*3^n*v%4=3

/-- The six-step and seven-step inputs live on disjoint crest residues. -/
theorem six_residue {c n : ℕ} (h : Chart c n) : c%64=57 ∧ c%8=1 := by
  obtain ⟨v,_,e,_⟩:=h
  have form : c+7=64*(2^n*v) := e.trans (by rw [pow_add];ring)
  omega

theorem seven_residue {c n : ℕ} (h : Seven c n) : c%128=109 ∧ c%8=5 := by
  obtain ⟨v,_,e,_⟩:=h
  have form : 9*c+43=128*(2^n*v) := e.trans (by rw [pow_add];ring)
  have r : 9*c+43 ≡ 0 [MOD 128] := Nat.modEq_zero_iff_dvd.mpr ⟨_,form⟩
  have z : c ≡ 109 [MOD 128] := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 128 9=1) (Nat.ModEq.add_right_cancel' 43 (r.trans (by decide)))
  change c%128=109 at z
  omega

theorem disjoint_charts {c n m : ℕ} (h : Chart c n) (s : Seven c m) : False := by
  have a:=(six_residue h).2
  have b:=(seven_residue s).2
  omega

private theorem phase_base (n : ℕ) : 3*3^n*3^n ≡ 3 [MOD 4] := by
  have factor : 3*3^n*3^n=3*(3^2)^n := by rw [pow_right_comm];ring
  rw [factor]
  simpa only [one_pow,Nat.mul_one] using
    ((show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow n).mul_left 3

private def slope (q g : ℕ) : ℕ := q*3^(g+1)

private def linear (q s g W j : ℕ) : ℕ := (q*(3^g*W)+s)/4+slope q g*j

private theorem coordinate (q s g W j : ℕ) (base : q*(3^g*W)+s=4*((q*(3^g*W)+s)/4)) :
    q*crest g W j+s=4*linear q s g W j := by
  unfold crest linear slope
  rw [pow_succ]
  calc q*(3^g*(W+12*j))+s=(q*(3^g*W)+s)+12*q*3^g*j := by ring
       _ = 4*((q*(3^g*W)+s)/4)+12*q*3^g*j := congrArg (·+12*q*3^g*j) base
       _ = _ := by ring

private theorem linear_add (q s g W J i : ℕ) :
    linear q s g W (J+i)=linear q s g W J+slope q g*i := by
  unfold linear;ring

private theorem slope_coprime {q : ℕ} (qc : Nat.Coprime 2 q) (g t : ℕ) :
    (2^t).Coprime (slope q g) :=
  (qc.mul_right ((by decide : Nat.Coprime 2 3).pow_right _)).pow_left _

/-- The seven-step input fixes one linear cofactor class for its clock. -/
theorem seven_iff {c y n : ℕ} (link : 9*c+43=4*y) :
    Seven c n ↔ y ≡ 2^(n+5)*3^n [MOD 2^(n+7)] := by
  let d:=2^(n+5)
  have dp : 0<d := by dsimp [d];positivity
  have per : 2^(n+7)=d*4 := by
    change 2^(n+7)=2^(n+5)*4
    rw [show n+7=(n+5)+2 by omega,pow_add];rfl
  have lift (v : ℕ) : 9*c+43=2^(n+7)*v ↔ y=d*v := by
    have scale : 2^(n+7)*v=4*(d*v) := by rw [per];ring
    rw [link,scale]
    exact ⟨Nat.eq_of_mul_eq_mul_left (by decide),congrArg (4*·)⟩
  have cp : Nat.Coprime 4 (3*3^n) :=
    (by decide : Nat.Coprime 4 3).mul_right ((by decide : Nat.Coprime 4 3).pow_right _)
  rw [per,←dyadic_phase_iff dp cp (phase_base n)]
  constructor
  · rintro ⟨v,vp,eqn,ph⟩
    exact ⟨v,vp,(lift v).mp eqn,ph⟩
  · rintro ⟨v,vp,eqn,ph⟩
    exact ⟨v,vp,(lift v).mpr eqn,ph⟩

theorem seven_unique {c n m : ℕ} (hn : Seven c n) (hm : Seven c m) : n=m := by
  obtain ⟨v,_,ev,pv⟩:=hn
  obtain ⟨u,_,eu,pu⟩:=hm
  have e:=phase_exponent_unique pv pu (ev.symm.trans eu)
  omega

/-- Exact seven-step population in any K whole periods at one clock. -/
theorem seven_count (g W J n K : ℕ) (phase : (3^g*W)%4=1) :
    (members (fun j s => Seven (crest g W j) s) J (2^(n+7)*K) n).card=K := by
  have cp:=slope_coprime (by decide : Nat.Coprime 2 9) g (n+7)
  obtain ⟨r,rp,crit⟩:=affine_residue (b:=linear 9 43 g W J) (t:=2^(n+5)*3^n) (by positivity) cp
  apply count_residue rp
  intro i
  have raw:=coordinate 9 43 g W (J+i) (by omega)
  rw [seven_iff raw,linear_add]
  exact crit i

/-- Accepted crest at one extra-height parameter on either physical head. -/
def Either (c n : ℕ) : Prop := Chart c n ∨ Seven c n

theorem unique {c n m : ℕ} (hn : Either c n) (hm : Either c m) : n=m := by
  rcases hn with hn|hn <;> rcases hm with hm|hm
  · exact clock_unique hn hm
  · exact (disjoint_charts hn hm).elim
  · exact (disjoint_charts hm hn).elim
  · exact seven_unique hn hm

/-- Per clock, any joint period contains two six-step indices and one
seven-step index. -/
theorem count_clock (g W J n K : ℕ) (phase : (3^g*W)%4=1) :
    (members (fun j s => Either (crest g W j) s) J (2^(n+7)*K) n).card=3*K := by
  let len:=2^(n+7)*K
  let a:=members (fun j s => Chart (crest g W j) s) J len n
  let b:=members (fun j s => Seven (crest g W j) s) J len n
  have union : members (fun j s => Either (crest g W j) s) J len n=a∪b := by
    ext j
    simp only [a,b,mem_members,mem_union,Either]
    aesop
  have dis : Disjoint a b := disjoint_left.mpr (fun _ h₁ h₂ =>
    disjoint_charts (mem_members.mp h₁).2.2 (mem_members.mp h₂).2.2)
  have period : len=2^(n+6)*(2*K) := by
    dsimp only [len];rw [show n+7=(n+6)+1 by omega,pow_succ];ring
  have ac : a.card=2*K := by
    dsimp only [a];rw [period];exact ShortTowerClockPopulation.count_clock g W J n (2*K) phase
  have bc : b.card=K := seven_count g W J n K phase
  rw [←show len=2^(n+7)*K by rfl,union,card_union_of_disjoint dis,ac,bc]
  omega

/-- Actual indices in the first N heights, over either of the two heads. -/
noncomputable def indices (g W J N : ℕ) : Finset ℕ :=
  covered (fun j s => Either (crest g W j) s) J N 6

theorem mem_indices {g W J N j : ℕ} :
    j ∈ indices g W J N ↔ J ≤ j ∧ j < J+2^(N+6) ∧ ∃ n<N,
      Chart (crest g W j) n ∨ Seven (crest g W j) n := mem_covered

/-- Exact joint count in every complete block, at any starting index. -/
theorem count (g W J N : ℕ) (phase : (3^g*W)%4=1) :
    (indices g W J N).card=3*(2^N-1) := by
  classical
  let on:=fun j n => Either (crest g W j) n
  have dis : (range N : Set ℕ).PairwiseDisjoint (members on J (2^(N+6))) := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun _ a b => ne (unique (mem_members.mp a).2.2 (mem_members.mp b).2.2))
  change ((range N).biUnion (members on J (2^(N+6)))).card=_
  rw [card_biUnion dis]
  calc ∑ n ∈ range N, (members on J (2^(N+6)) n).card =
         ∑ n ∈ range N, 3*2^(N-1-n) := by
           apply sum_congr rfl
           intro n hn
           have lt:=mem_range.mp hn
           rw [show N+6=(n+7)+(N-1-n) by omega,pow_add]
           exact count_clock g W J n _ phase
       _ = 3*(∑ n ∈ range N, 2^(N-1-n)) := (mul_sum ..).symm
       _ = _ := by rw [sum_range_reflect (fun n => 2^n) N];simp [Nat.geomSum_eq (show 2 ≤ 2 by decide)]

/-- Actual indices in a window without truncating the possible clocks. -/
noncomputable def allIndices (g W J len : ℕ) : Finset ℕ := by
  classical
  exact (Ico J (J+len)).filter (fun j => ∃ n, Either (crest g W j) n)

theorem mem_all {g W J len j : ℕ} :
    j ∈ allIndices g W J len ↔ J ≤ j ∧ j < J+len ∧ ∃ n, Either (crest g W j) n := by
  classical
  simp only [allIndices,mem_filter,mem_Ico,and_assoc]

private def tail (q s d g W j n : ℕ) : Prop := 2^(n+d) ∣ linear q s g W j

private theorem tail_of {q s d g W j h n v : ℕ} (le : n ≤ h)
    (base : q*(3^g*W)+s=4*((q*(3^g*W)+s)/4))
    (eqn : q*crest g W j+s=2^(h+d+2)*v) : tail q s d g W j n := by
  have eq' : 4*linear q s g W j=4*(2^(h+d)*v) :=
    (coordinate q s g W j base).symm.trans (eqn.trans (by rw [pow_add _ (h+d) 2];ring))
  have form : linear q s g W j=2^(h+d)*v := by omega
  unfold tail
  rw [form]
  exact dvd_trans (pow_dvd_pow 2 (by omega)) (dvd_mul_right _ _)

private theorem tail_count {q : ℕ} (qc : (2:ℕ).Coprime q) (s d g W J n K : ℕ) :
    (members (tail q s d g W) J (2^(n+d)*K) n).card=K := by
  obtain ⟨r,rp,h⟩:=affine_residue (b:=linear q s g W J) (t:=0)
    (by positivity) (slope_coprime qc g (n+d))
  apply count_residue rp
  intro i
  rw [tail,linear_add,←Nat.modEq_zero_iff_dvd]
  exact h i

/-- Even after admitting all later clocks, the count in any complete
dyadic block differs from 3·2^N by at most three indices. -/
theorem all_block (g W J N : ℕ) (phase : (3^g*W)%4=1) :
    3*(2^N-1) ≤ (allIndices g W J (2^(N+6))).card ∧
      (allIndices g W J (2^(N+6))).card ≤ 3*2^N+3 := by
  classical
  let p:=2^(N+6)
  let a:=members (tail 1 7 4 g W) J p N
  let b:=members (tail 9 43 5 g W) J p N
  have sub : indices g W J N ⊆ allIndices g W J p := by
    intro j hj
    obtain ⟨x,y,n,_,h⟩:=mem_indices.mp hj
    exact mem_all.mpr ⟨x,y,n,h⟩
  have sup : allIndices g W J p ⊆ indices g W J N ∪ (a∪b) := by
    intro j hj
    obtain ⟨left,right,n,h⟩:=mem_all.mp hj
    by_cases early : n<N
    · exact mem_union_left _ (mem_indices.mpr ⟨left,right,n,early,h⟩)
    apply mem_union_right
    rcases h with ⟨v,_,eqn,_⟩|⟨v,_,eqn,_⟩
    · apply mem_union_left
      refine mem_members.mpr ⟨left,right,tail_of (h:=n) (n:=N) (d:=4) (v:=v) (by omega) (by simp only [Nat.one_mul];omega) ?_⟩
      simpa only [Nat.one_mul] using eqn
    · apply mem_union_right
      exact mem_members.mpr ⟨left,right,tail_of (h:=n) (n:=N) (d:=5) (by omega) (by omega) eqn⟩
  have ac : a.card=4 := by
    change (members _ J (2^(N+6)) N).card=4
    rw [show 2^(N+6)=2^(N+4)*4 by rw [show N+6=(N+4)+2 by omega,pow_add];rfl]
    exact tail_count (by decide : Nat.Coprime 2 1) _ _ _ _ _ _ _
  have bc : b.card=2 := by
    change (members _ J (2^(N+6)) N).card=2
    rw [show 2^(N+6)=2^(N+5)*2 by rw [show N+6=(N+5)+1 by omega,pow_succ]]
    exact tail_count (by decide : Nat.Coprime 2 9) _ _ _ _ _ _ _
  have lo:=card_le_card sub
  have up:=(card_le_card sup).trans (card_union_le ..)
  have ab:=card_union_le a b
  rw [count _ _ _ _ phase] at lo up
  change _ ≤ (allIndices g W J p).card ∧ (allIndices g W J p).card ≤ _
  have pp : 0<2^N := by positivity
  omega

private theorem all_add (g W J l r : ℕ) : (allIndices g W J (l+r)).card =
    (allIndices g W J l).card + (allIndices g W (J+l) r).card := by
  classical
  have eqn : allIndices g W J (l+r)=allIndices g W J l ∪ allIndices g W (J+l) r := by
    ext j
    simp only [mem_all,mem_union]
    constructor
    · rintro ⟨lo,hi,h⟩
      by_cases right : J+l ≤ j
      · exact Or.inr ⟨right,by omega,h⟩
      · exact Or.inl ⟨lo,by omega,h⟩
    · rintro (⟨lo,hi,h⟩|⟨lo,hi,h⟩) <;> exact ⟨by omega,by omega,h⟩
  have dis : Disjoint (allIndices g W J l) (allIndices g W (J+l) r) := by
    apply disjoint_left.mpr
    intro j ha hb
    have l:=(mem_all.mp ha).2.1
    have r:=(mem_all.mp hb).1
    omega
  rw [eqn,card_union_of_disjoint dis]

private theorem all_le (g W J len : ℕ) : (allIndices g W J len).card ≤ len := by
  classical
  have le : allIndices g W J len ⊆ Ico J (J+len) := by
    intro j h
    exact mem_Ico.mpr ⟨(mem_all.mp h).1,(mem_all.mp h).2.1⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card le

private theorem blocks (g W J N k : ℕ) (phase : (3^g*W)%4=1) :
    let p:=2^(N+6)
    3*(p*k) ≤ 64*(allIndices g W J (p*k)).card+192*k ∧
      64*(allIndices g W J (p*k)).card ≤ 3*(p*k)+192*k := by
  let p:=2^(N+6)
  have size : p=64*2^N := by dsimp only [p];rw [pow_add];ring
  have hp : 0<2^N := by positivity
  change 3*(p*k) ≤ 64*(allIndices g W J (p*k)).card+192*k ∧
    64*(allIndices g W J (p*k)).card ≤ 3*(p*k)+192*k
  induction k with
  | zero =>
    have empty:=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (all_le g W J 0))
    simp [empty]
  | succ k ih =>
    have part:=all_block g W (J+p*k) N phase
    change 3*(2^N-1) ≤ (allIndices g W (J+p*k) p).card ∧
      (allIndices g W (J+p*k) p).card ≤ 3*2^N+3 at part
    rw [Nat.mul_succ p,all_add]
    omega

/-- A uniform error estimate for arbitrary interval lengths, with an
independently chosen dyadic block scale N. -/
theorem discrepancy (g W J N M : ℕ) (phase : (3^g*W)%4=1) :
    let p:=2^(N+6)
    3*M ≤ 64*(allIndices g W J M).card+192*(M/p)+64*p ∧
      64*(allIndices g W J M).card ≤ 3*M+192*(M/p)+64*p := by
  let p:=2^(N+6)
  let k:=M/p
  let r:=M%p
  change 3*M ≤ 64*(allIndices g W J M).card+192*k+64*p ∧
    64*(allIndices g W J M).card ≤ 3*M+192*k+64*p
  have mf : M=p*k+r := by dsimp only [k,r];rw [Nat.add_comm,Nat.mod_add_div]
  have rlim : r<p := Nat.mod_lt _ (by dsimp [p];positivity)
  have add : (allIndices g W J M).card=(allIndices g W J (p*k)).card+(allIndices g W (J+p*k) r).card := by
    conv_lhs => rw [mf,all_add]
  have rest:=all_le g W (J+p*k) r
  have whole:=blocks g W J N k phase
  change 3*(p*k) ≤ 64*(allIndices g W J (p*k)).card+192*k ∧
    64*(allIndices g W J (p*k)).card ≤ 3*(p*k)+192*k at whole
  omega

private theorem ratio_bound {C M p k : ℕ} (mp : 0<M) (pp : 0<p) (kp : p*k ≤ M)
    (lo : 3*M ≤ 64*C+192*k+64*p) (hi : 64*C ≤ 3*M+192*k+64*p) :
    |(C:ℝ)/M-3/64| ≤ 3/(p:ℝ)+(p:ℝ)/M := by
  have mr : 0<(M:ℝ) := by exact_mod_cast mp
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have kr : (p:ℝ)*k ≤ M := by exact_mod_cast kp
  have lr : (3:ℝ)*M ≤ 64*C+192*k+64*p := by exact_mod_cast lo
  have hr : (64:ℝ)*C ≤ 3*M+192*k+64*p := by exact_mod_cast hi
  have a:=mul_le_mul_of_nonneg_right lr pr.le
  have b:=mul_le_mul_of_nonneg_right hr pr.le
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith only [a,b,kr]

/-- Even when the start of the interval varies with its length, the
untruncated proportion tends to 3/64 along the canonical cofactor ray. -/
theorem moving_density (g W : ℕ) (start : ℕ → ℕ) (phase : (3^g*W)%4=1) :
    Filter.Tendsto (fun M : ℕ => ((allIndices g W (start M) M).card : ℝ)/M)
      Filter.atTop (nhds (3/64 : ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hn⟩:=exists_nat_gt ((6:ℝ)/ε)
  let p:=2^(N+6)
  have bound : (N:ℝ) ≤ p := by
    exact_mod_cast (show N < 2^N from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide : 0<2) (show N ≤ N+6 by omega))
  have pp : 0<p := by dsimp [p];positivity
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have first : (3:ℝ)/p < ε/2 := by
    apply (div_lt_iff₀ pr).mpr
    have e:=(div_lt_iff₀ he).mp (hn.trans_le bound)
    nlinarith only [e]
  obtain ⟨L,limit⟩:=exists_nat_gt (2*(p:ℝ)/ε)
  refine ⟨L,fun M hM => ?_⟩
  have lim : 2*(p:ℝ)/ε < M := limit.trans_le (by exact_mod_cast hM)
  have mr : 0<(M:ℝ) := lt_trans (by positivity) lim
  have mp : 0<M := by exact_mod_cast mr
  have second : (p:ℝ)/M < ε/2 := by
    apply (div_lt_iff₀ mr).mpr
    have e:=(div_lt_iff₀ he).mp lim
    nlinarith only [e]
  have d:=discrepancy g W (start M) N M phase
  have k : p*(M/p) ≤ M := by rw [Nat.mul_comm];exact Nat.div_mul_le_self M p
  have h:=ratio_bound mp pp k d.1 d.2
  rw [Real.dist_eq]
  exact h.trans_lt (by linarith only [first,second])

/-- Natural density of canonical cofactor indices on either head, with
all possible ordinary clocks included. -/
theorem density (g W J : ℕ) (phase : (3^g*W)%4=1) :
    Filter.Tendsto (fun M : ℕ => ((allIndices g W J M).card : ℝ)/M)
      Filter.atTop (nhds (3/64 : ℝ)) := moving_density g W (fun _ => J) phase

end CollatzConjecture.PairedShortTowerCounts
