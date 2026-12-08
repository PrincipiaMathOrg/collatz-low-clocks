import Collatz.Community.Ledger.VerifiedHeavyMinima
import Collatz.Community.Ledger.HeavyMinimaCount
import Mathlib
import Collatz.Community.Ledger.CycleCounterexampleReduction
import Collatz.Community.Ledger.InitialSiblingDepth

namespace CollatzConjecture.DiscretePair

open TripleCost

private theorem g_le_inv {x : ℝ} (hx : 0< x) : g x ≤ 1/x := by
  rw [g_eq_log hx]
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/x)
  linarith

private theorem small_run_height {r x y : ℕ}
    (hr : r ≤ 3) (h : 2^r*(2*y+1)=3^r*(x+1)) :
    8*(2*y+1) ≤ 27*(x+1) := by
  have hp : 8*3^r ≤ 27*2^r := by interval_cases r <;> decide
  apply Nat.le_of_mul_le_mul_left (c:=2^r) _ (by positivity)
  calc
    2^r * (8*(2*y+1)) = 8*(2^r*(2*y+1)) := by ring
    _ = (8*3^r)*(x+1) := by rw [h]; ring
    _ ≤ (27*2^r)*(x+1) := Nat.mul_le_mul_right _ hp
    _ = 2^r*(27*(x+1)) := by ring

private theorem large_run_height {r x y : ℕ}
    (hr : 4 ≤ r) (h : 2^r*(2*y+1)=3^r*(x+1)) :
    81*(x+1) ≤ 16*(2*y+1) := by
  have hp : 81*2^r ≤ 16*3^r := by
    clear h
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r _ ih =>
      rw [pow_succ,pow_succ]
      nlinarith only [ih,Nat.zero_le (3^r)]
  apply Nat.le_of_mul_le_mul_left (c:=2^r) _ (by positivity)
  calc
    2^r*(81*(x+1)) = (81*2^r)*(x+1) := by ring
    _ ≤ (16*3^r)*(x+1) := Nat.mul_le_mul_right _ hp
    _ = 16*(2^r*(2*y+1)) := by rw [h]; ring
    _ = 2^r * (16*(2*y+1)) := by ring

/-- The fractional four-rise threshold in the actual affine episode
strengthens the low→high pair budget for every verified floor B≥ 2. -/
theorem discrete_pair_bound {B x y r a : ℕ} (hB : 2 ≤ B)
    (hx : B ≤ x) (hy : 2*B < y) (hr : 1 ≤ r)
    (p : AffineWord (List.replicate (r-1) 1 ++ [2]) x y) :
    (B:ℝ)*(cost a x + cost 2 y) ≤ 97/81 := by
  have hrun : 2^r*(2*y+1) = 3^r*(x+1) := by
    simpa using HeavyEpisode.shifted_identity hr (by decide) p
  have hBp : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0< B)
  have hxp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0< x)
  have hyp : 0 < (y:ℝ) := by exact_mod_cast (by omega : 0< y)
  have hxc := (cost_le_g a hxp).trans (g_le_inv hxp)
  have hyc : cost 2 y ≤ 1/(2*(y:ℝ)+1) := by
    rw [cost_two_eq hyp]
    exact g_le_inv (by positivity)
  have hxx : (B:ℝ)*cost a x ≤ B/x := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hxc hBp.le
  have hyy : (B:ℝ)*cost 2 y ≤ B/(2*(y:ℝ)+1) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hyc hBp.le
  rcases le_or_gt r 3 with h | h
  · have hsmall := small_run_height h hrun
    have hx9 : 9*(B:ℝ) ≤ 8*x := by exact_mod_cast (by omega : 9*B ≤ 8*x)
    have hy4 : 4*(B:ℝ) ≤ 2*y+1 := by exact_mod_cast (by omega : 4*B ≤ 2*y+1)
    have hxval : (B:ℝ)/x ≤ 8/9 := (div_le_div_iff₀ hxp (by norm_num)).mpr (by linarith)
    have hyval : (B:ℝ)/(2*y+1) ≤ 1/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith)
    rw [mul_add]
    linarith
  · have hlarge := large_run_height (by omega) hrun
    have hy81 : 81*(B:ℝ) ≤ 16*(2*y+1) := by exact_mod_cast (by omega : 81*B ≤ 16*(2*y+1))
    have hxval : (B:ℝ)/x ≤ 1 := (div_le_one hxp).mpr (by exact_mod_cast hx)
    have hyval : (B:ℝ)/(2*y+1) ≤ 16/81 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith)
    rw [mul_add]
    linarith

end CollatzConjecture.DiscretePair

namespace CollatzConjecture.DiscreteCycleMean

private noncomputable def upper : Bool → Bool → ℝ
  | true, true => 1/2
  | true, false => 1/4
  | false, true => 1
  | false, false => 1/2

private def transfer : Bool → Bool → Bool → ℝ → ℝ
  | false,true,false,c => 1-c
  | _,_,_,_ => 0

private noncomputable def potential : Bool → Bool → ℝ
  | false,true => 65/162
  | true,true => 1/3
  | _,false => 0

private theorem local_bound (u v w z : Bool) (b c : ℝ)
    (h : c ≤ upper v w)
    (hp : u=false → v=true → w=false → b+c ≤ 97/81) :
    c + transfer v w z c - transfer u v w b ≤
      97/162 + potential v w - potential u v := by
  cases u <;> cases v <;> cases w <;> cases z <;>
    norm_num [upper,transfer,potential] at * <;> linarith

/-- On each large-small-large pattern the pair bound redistributes the
two costs. The displayed local potential then telescopes exactly over the
cyclic order, including cycles that repeat a vertex within a three-window. -/
theorem sum_le {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (small : ι → Bool)
    (c : ι → ℝ)
    (hc : ∀ i, c i ≤ if small i then (if small (σ i) then 1/2 else 1/4)
      else (if small (σ i) then 1 else 1/2))
    (hp : ∀ i, small i=false → small (σ i)=true → small (σ (σ i))=false →
      c i+c (σ i) ≤ 97/81) : ∑ i, c i ≤ (Fintype.card ι : ℝ)*(97/162) := by
  let t (i : ι) := transfer (small i) (small (σ i)) (small (σ (σ i))) (c i)
  let g (i : ι) := potential (small i) (small (σ i))
  have h (i : ι) : c i+t i-t (σ.symm i) ≤ 97/162+g i-g (σ.symm i) := by
    have hb : c i ≤ upper (small i) (small (σ i)) := by
      have hh := hc i
      cases hi : small i <;> cases hj : small (σ i) <;> simpa [upper,hi,hj] using hh
    have hpair := hp (σ.symm i)
    simp only [Equiv.apply_symm_apply] at hpair
    simpa only [g,t,Equiv.apply_symm_apply] using
      local_bound (small (σ.symm i)) (small i) (small (σ i)) (small (σ (σ i)))
        (c (σ.symm i)) (c i) hb hpair
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp σ.symm t,
    Equiv.sum_comp σ.symm g,add_sub_cancel_right,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] using hs

end CollatzConjecture.DiscreteCycleMean

namespace CollatzConjecture.HeavyCyclic

open BinaryAlphabet TripleCost

private theorem scaled_g_le {B t K : ℝ} (hB : 0 ≤ B) (ht : 0 < t) (hKt : B ≤ K*t) :
    B*g t ≤ K := by
  have he : g t ≤ 1/t := by
    rw [g_eq_log ht]
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/t)
    linarith
  calc
    B*g t ≤ B*(1/t) := mul_le_mul_of_nonneg_left he hB
    _ = B/t := by ring
    _ ≤ _ := (div_le_iff₀ ht).mpr hKt

/-- The four elementary normalized costs from the exponent and the next
verified predecessor. The Boolean true marks exponent two. -/
private theorem type_cost {B y a d : ℕ} (hB : 0 < B) (hy : B ≤ y) (hd : 2 ≤ d)
    (hh : 3 ≤ d → 2*B ≤ y) :
    (B:ℝ)*cost a y ≤ if decide (a=2) then
      (if decide (d=2) then 1/2 else 1/4) else (if decide (d=2) then 1 else 1/2) := by
  have hBr : 0 ≤ (B:ℝ) := by positivity
  have hyr : 0 < (y:ℝ) := by exact_mod_cast hB.trans_le hy
  have hbase : (B:ℝ) ≤ y := by exact_mod_cast hy
  have hbig (h : d ≠ 2) : 2*(B:ℝ) ≤ y := by exact_mod_cast hh (by omega)
  by_cases ha : a=2
  · subst a
    rw [cost_two_eq hyr]
    by_cases h : d=2
    · simp [h]
      exact scaled_g_le hBr (by positivity) (by linarith)
    · simp [h]
      exact scaled_g_le hBr (by positivity) (by linarith [hbig h])
  · have hg := mul_le_mul_of_nonneg_left (cost_le_g a hyr) hBr
    by_cases h : d=2
    · simp [ha,h]
      exact hg.trans (scaled_g_le hBr hyr (by linarith))
    · simp [ha,h]
      exact hg.trans (scaled_g_le hBr hyr (by linarith [hbig h]))

/-- A verified floor and the actual discrete rise length strengthen the
cyclic defect coefficient to 97/162 per minimum. -/
theorem defect_le_discrete_verified (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1)
    {B : ℕ} (hB : 2 ≤ B) (verified : CycleHeightGap.LowConverges B) :
    (w.sum:ℝ)*Real.log 2 - (w.length:ℝ)*Real.log 3 ≤
      (w.countP (fun a => decide (2 ≤ a)) : ℝ) * (97/(162*(B:ℝ))) := by
  let σ := finRotate (heavy w).card
  let small (i : Fin (heavy w).card) := decide (exponent w i=2)
  let c (i : Fin (heavy w).card) := (B:ℝ)*cost (exponent w i) (endpoint w i)
  have floor (i : Fin (heavy w).card) : B ≤ endpoint w i :=
    (CycleHeightGap.bad_start_gt verified (phaseHeight_pos w hd _)
      (endpoint_not_reachesOne w ha hd hi hne i)).le
  have hc (i) : c i ≤ if small i then (if small (σ i) then 1/2 else 1/4)
      else (if small (σ i) then 1 else 1/2) :=
    type_cost (by omega) (floor i) (exponent_heavy w (σ i))
      (fun h => (endpoint_double_floor_of_successor w ha hd hi hne verified i h).le)
  have hpair (i) (_u : small i=false) (v : small (σ i)=true) (z : small (σ (σ i))=false) :
      c i + c (σ i) ≤ 97/81 := by
    have hv : exponent w (σ i)=2 := of_decide_eq_true v
    have hz : exponent w (σ (σ i)) ≠ 2 := of_decide_eq_false z
    have hge := exponent_heavy w (σ (σ i))
    have hy := endpoint_double_floor_of_successor w ha hd hi hne verified (σ i)
      (show 3 ≤ exponent w (σ (σ i)) by omega)
    have hp := consecutive_episode w ha hd hi i
    change AffineWord _ _ _ at hp
    change AffineWord (List.replicate (episodeLength w i-1) 1 ++ [exponent w (σ i)])
      (endpoint w i) (endpoint w (σ i)) at hp
    rw [hv] at hp
    have h := DiscretePair.discrete_pair_bound (a:=exponent w i) hB (floor i) hy
      (episodeLength_pos w i) hp
    simpa only [c,hv,mul_add] using h
  have hs := DiscreteCycleMean.sum_le σ small c hc hpair
  dsimp only [c] at hs
  rw [←Finset.mul_sum, ←defect_eq_sum_cost w ha hd hi, Fintype.card_fin,card_heavy] at hs
  have hBr : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0< B)
  calc
    _ ≤ ((w.countP (fun a => decide (2 ≤ a)):ℝ)*(97/162))/B :=
      (le_div_iff₀ hBr).mpr (by linarith only [hs])
    _ = _ := by ring

end CollatzConjecture.HeavyCyclic

namespace CollatzConjecture.HeavyCount

/-- The verified million-state convergence floor discharges the scalar input. -/
theorem seventeen_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 17 ≤ w.countP (fun a => decide (2 ≤ a)) :=
  seventeen_le_heavy_of_defect w ha hd hi hne
    (HeavyVerifiedActual.defect_le_five_eighths_million w ha hd hi hne)

end CollatzConjecture.HeavyCount

namespace CollatzConjecture.HeavyActualMinima

open BinaryAlphabet HeavyCyclic PrimitiveCycleReduction Function

/-- Strict local minimum of the actual shortcut trajectory, with its
predecessor and successor at successive shortcut times. -/
def MinimumVisited (x y : ℕ) : Prop :=
  ∃ t : ℕ, y < shortcutStep^[t] x ∧ shortcutStep^[t+1] x = y ∧ y < shortcutStep^[t+2] x

theorem endpoint_visited (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (i : Fin (heavy w).card) : MinimumVisited (cycleValue w) (endpoint w i) := by
  let j := edge w i
  let a := phaseExponent w j
  let x := phaseHeight w j
  let y := endpoint w i
  have hj : 2 ≤ a := exponent_heavy w i
  have he : 2^a*y = 3*x+1 := by simpa only [hi,a,y,x,j,endpoint] using phaseHeight_edge w hd (edge w i)
  let u := w.take j.val
  let v := w.drop j.val
  have hsplit : u++v=w := List.take_append_drop _ _
  have hrot : v++u=w.rotate j.val := by
    rw [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt j.isLt]
  have hpref := affineWord_prefix_of_integral_root u v (hsplit.symm ▸ hd) (hsplit.symm ▸ hi)
  rw [hsplit,hrot,←phaseHeight_eq_cycleValue_rotate w hd hi j] at hpref
  have hpre := InitialSiblingMerger.shortcut_of_affineWord hpref
    (fun b hb => ha b (List.mem_of_mem_take hb))
  have hpow : 2^(a-1)*(2*y)=3*x+1 := by
    rw [←Nat.mul_assoc,←pow_succ,show a-1+1=a by omega,he]
  have hlast := InitialSiblingMerger.shortcut_of_affine_step (by omega : 0 < a-1) hpow
  have ht : shortcutStep^[a-1+u.sum] (cycleValue w) = 2*y := by
    rw [iterate_add_apply,hpre]; exact hlast
  have hypos : 0 < y := phaseHeight_pos w hd _
  have heven : shortcutStep (2*y) = y := by simp [shortcutStep]
  have hodd : ¬ Even y := Nat.not_even_iff_odd.mpr (endpoint_odd w ha hd hi i)
  have hnext : y < shortcutStep y := by rw [shortcutStep,ite_eq_right hodd]; omega
  refine ⟨a-1+u.sum, ?_, ?_, ?_⟩
  · change y < _
    rw [ht]; omega
  · rw [iterate_succ_apply',ht]; exact heven
  · change y < shortcutStep^[a-1+u.sum+1+1] (cycleValue w)
    rw [iterate_succ_apply',iterate_succ_apply',ht,heven]; exact hnext

theorem endpoint_injective (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hp : PrimitiveRotations w) : Injective (endpoint w) := by
  intro i j he
  have h := phaseHeight_injective w hd ha hp he
  have hx := (finRotate w.length).injective h
  unfold edge at hx
  exact (Finset.orderIsoOfFin (heavy w) rfl).injective (Subtype.ext hx)

/-- Any all-word heavy-count bound applies to distinct actual shortcut minima
on a primitive representative of a hypothetical nontrivial periodic orbit. -/
theorem exists_distinct_minima {H : ℕ} (hn : ¬ NoNontrivialCycle)
    (hc : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w ≠ 1 → H ≤ w.countP (fun a => decide (2 ≤ a))) :
    ∃ w : List ℕ, CycleCounterexampleReduction.Counterexample w ∧
      ∃ f : Fin H → ℕ, Injective f ∧ ∀ i, MinimumVisited (cycleValue w) (f i) := by
  obtain ⟨w,hw⟩ := CycleCounterexampleReduction.exists_counterexample_of_not_noNontrivialCycle hn
  have sizes := hc w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial
  rw [←card_heavy] at sizes
  refine ⟨w,hw,fun i => endpoint w (Fin.castLE sizes i),?_,fun i =>
    endpoint_visited w hw.exponents_pos hw.denominator_pos hw.integral _⟩
  intro i j h
  have he := endpoint_injective w hw.exponents_pos hw.denominator_pos hw.primitive h
  exact Fin.ext (congrArg (fun k : Fin (heavy w).card => k.val) he)


private theorem shortcut_dyadic (k y : ℕ) : shortcutStep^[k] (2^k*y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply,pow_succ,show 2^k*2*y=2*(2^k*y) by ring]
    simpa only [shortcutStep,ite_eq_left (even_two_mul _),Nat.mul_div_cancel_left _ (by decide : 0< 2)]
      using ih

/-- A specified nontrivial ordinary periodic point has a forward shortcut
trajectory with H distinct strict local minima. Any return time is allowed;
the representative is reduced before counting the distinct physical states. -/
theorem distinct_minima_on_given_periodic_orbit {n p H : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : collatzStep^[p] n=n) (hbad : ¬(n=1 ∨ n=2 ∨ n=4))
    (hc : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w ≠ 1 → H ≤ w.countP (fun a => decide (2 ≤ a))) :
    ∃ f : Fin H → ℕ, Injective f ∧ ∀ i, MinimumVisited n (f i) := by
  obtain ⟨b,y,hy,hny⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hsh : shortcutStep^[b] n=y := by rw [hny]; exact shortcut_dyadic b y
  have hor : collatzStep^[b] n=y := by rw [hny]; exact iterate_collatzStep_two_pow_mul y b
  have hypo : collatzStep^[p] y=y := by
    rw [←hor,←iterate_add_apply,Nat.add_comm p b,iterate_add_apply,hper]
  have hn1 : y ≠ 1 := fun he => hbad
    (PeriodicStateConvergence.periodic_mem_trivial_of_reachesOne hp hper ⟨b,hor.trans he⟩)
  obtain ⟨w,hw,ha,hlen⟩ := affineWord_of_odd_iterate hy hy hypo
  have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
  have hd := cycleDenominator_pos_of_affineWord hne hw
  have hr := cycleRoot_of_affineWord hne hw
  have hi : (cycleRoot w).den = 1 := by simp [hr]
  have hh : cycleRoot w ≠ 1 := by rw [hr]; exact_mod_cast hn1
  obtain ⟨v,_,hroot,hv⟩ := CycleCounterexampleReduction.exists_reduced_counterexample w ha hd hi hh
  have hsize := hc v hv.exponents_pos hv.denominator_pos hv.integral hv.nontrivial
  rw [←card_heavy] at hsize
  have heq : cycleValue v = y := by
    have := (cycleRoot_eq_cycleValue hv.denominator_pos hv.integral).symm.trans (hroot.trans hr)
    exact_mod_cast this
  refine ⟨fun i => endpoint v (Fin.castLE hsize i), ?_, ?_⟩
  · intro i j he
    have hf := endpoint_injective v hv.exponents_pos hv.denominator_pos hv.primitive he
    exact Fin.ext (congrArg (fun k : Fin (heavy v).card => k.val) hf)
  · intro i
    obtain ⟨t,he,he',he''⟩ := endpoint_visited v hv.exponents_pos hv.denominator_pos hv.integral
      (Fin.castLE hsize i)
    rw [heq] at he he' he''
    refine ⟨t+b,by simpa only [iterate_add_apply,hsh] using he,?_,?_⟩
    · rw [show t+b+1=t+1+b by omega,iterate_add_apply,hsh]
      exact he'
    · rw [show t+b+2=t+2+b by omega,iterate_add_apply,hsh]
      exact he''

end CollatzConjecture.HeavyActualMinima
