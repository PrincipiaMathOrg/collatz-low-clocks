import Collatz.Community.Ledger.Native113PhysicalTheoryB

/-! A uniform actual two-run cut beyond the scalar-only relaxation.
The existing complete-run normalization, fast determinant, cancelled branch
identities and interval checker retain all original authors' credit.
The old coarse middle bin crossed1/2; the refined interval[.48,.495]
has a uniformly positive forbidden fast margin. No F71, prime/Padé,
supplied Growth, matrix, integer-master or generic nonvanishing premise.
This proves a local input for the181 high-path resource, not the full
global1.40117 theorem or the181 conclusion. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181CoupledCuts
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization ConsecutiveRunInterval ActualConsecutiveRunPoint
open ActualFastEndpoint FastEndpointFinite
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def env : Fin 11 → I :=
  ![⟨19/12,317/200⟩,⟨0,1/20000⟩,
    ⟨0,1/100⟩,⟨12/25,99/200⟩,⟨0,1/100⟩,
    ⟨(8/5)/(6521/5000),317/200⟩,⟨8/5,(317/200)*(6521/5000)⟩,
    ⟨0,1/100⟩,⟨0,1/100⟩,
    ⟨0,(317/200)/(2:ℚ)^40⟩,⟨0,(317/200)^2/(2:ℚ)^40⟩]

theorem checked : check env (317/200) (6521/5000) (1/5000)=true := by decide +kernel

/-- Coupling the actual two masters bounds their total height ratio by1.6.
No estimate on that ratio is assumed. -/
theorem point_bound (p : Point) (dom : Domain p 20000 200)
    (hg : p.h2≤p.h1*growth p.a1)
    (ha0 : p.a0≤1/100) (ha1lo : 12/25≤p.a1) (ha1hi : p.a1≤99/200)
    (ha2 : p.a2≤1/100)
    (hf : p.h1+1/5000≤p.h2 →
      ConsecutiveRunCancellation.margin2A (data (realEnv p))<0) : p.h2≤8/5 := by
  have hG : growth p.a1≤(6521/5000:ℝ) := by
    dsimp only [growth]
    linarith only [ha1lo]
  have hprod : p.h2≤p.h1*(6521/5000:ℝ) :=
    hg.trans (mul_le_mul_of_nonneg_left hG dom.h1.1)
  by_contra! hn
  have hx : (8/5:ℝ)/(6521/5000)≤p.h1 :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<6521/5000)).mpr
      (by linarith only [hn,hprod])
  have hy : p.h2≤(317/200:ℝ)*(6521/5000) :=
    hprod.trans (mul_le_mul_of_nonneg_right dom.h1.2 (by norm_num))
  have hm : ∀ a,(env a).Mem (realEnv p a) := by
    intro a
    fin_cases a
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact dom.theta
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact dom.t
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact ⟨dom.a0.1,ha0⟩
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact ⟨ha1lo,ha1hi⟩
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact ⟨dom.a2.1,ha2⟩
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact ⟨hx,dom.h1.2⟩
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact ⟨hn.le,hy⟩
    · have heq : (200:ℝ)/20000=1/100 := by norm_num
      have hv : 0≤p.v0 ∧ p.v0≤(1/100:ℝ) := ⟨dom.v0.1,by rw [←heq];exact dom.v0.2⟩
      dsimp only [env,realEnv,I.Mem]
      push_cast
      exact hv
    · have heq : (200:ℝ)/20000=1/100 := by norm_num
      have hv : 0≤p.v1 ∧ p.v1≤(1/100:ℝ) := ⟨dom.v1.1,by rw [←heq];exact dom.v1.2⟩
      dsimp only [env,realEnv,I.Mem]
      push_cast
      exact hv
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact dom.e0
    · dsimp only [env,realEnv,I.Mem]
      push_cast
      exact dom.e1
  have hprod' : realEnv p 6≤((6521/5000:ℚ):ℝ)*realEnv p 5 := by
    change p.h2≤((6521/5000:ℚ):ℝ)*p.h1
    norm_num
    linarith only [hprod]
  apply check_sound checked hm dom.a2.1 hprod'
  intro hs
  apply hf
  change p.h1+((1/5000:ℚ):ℝ)≤p.h2 at hs
  norm_num at hs
  exact hs

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- The actual local-span formulation has no total cycle-count cap. -/
theorem actual_pair_of_local_spans (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hb : (20000:ℝ)≤height w s b) (hj : (20000:ℝ)≤height w s j)
    (hk : (20000:ℝ)≤height w s k)
    (hv0 : ((j-b:ℕ):ℝ)*100≤height w s b)
    (hv1 : ((k-j:ℕ):ℝ)*100≤height w s b)
    (ha0 : alpha w s b≤1/100)
    (ha1lo : 12/25≤alpha w s j) (ha1hi : alpha w s j≤99/200)
    (ha2 : alpha w s k≤1/100) :
    height w s k≤(8/5:ℝ)*height w s b := by
  have d := actual_domain w ha hd hi s he0 he1 20000 (by norm_num)
    hb hj hk (heavy w).card le_rfl
  have hpos := height_pos w ha hd hi s b
  have hν0 : (actualPoint w s b j k).v0≤(200:ℝ)/20000 := by
    change ((j-b:ℕ):ℝ)/height w s b≤(200:ℝ)/20000
    apply (div_le_div_iff₀ hpos (by norm_num)).mpr
    nlinarith only [hv0]
  have hν1 : (actualPoint w s b j k).v1≤(200:ℝ)/20000 := by
    change ((k-j:ℕ):ℝ)/height w s b≤(200:ℝ)/20000
    apply (div_le_div_iff₀ hpos (by norm_num)).mpr
    nlinarith only [hv1]
  have dom : Domain (actualPoint w s b j k) 20000 200 :=
    ⟨d.theta,d.t,d.a0,d.a1,d.a2,d.h1,d.h2,⟨d.v0.1,hν0⟩,⟨d.v1.1,hν1⟩,d.e0,d.e1⟩
  have h := point_bound (actualPoint w s b j k) dom
    (actual_pair_growth w ha hd hi s he0 he1).2 ha0 ha1lo ha1hi ha2
    (actual_fast_margin w ha hd hi s he0 he1 hb hj hk)
  exact (div_le_iff₀ hpos).mp h

/-- All candidates for181 satisfy the local-span conditions automatically.
The slightly broader200-count specialization uses no F71 or growth input. -/
theorem actual_pair (hc : (heavy w).card≤200)
    (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hb : (20000:ℝ)≤height w s b) (hj : (20000:ℝ)≤height w s j)
    (hk : (20000:ℝ)≤height w s k)
    (ha0 : alpha w s b≤1/100)
    (ha1lo : 12/25≤alpha w s j) (ha1hi : alpha w s j≤99/200)
    (ha2 : alpha w s k≤1/100) :
    height w s k≤(8/5:ℝ)*height w s b := by
  have h0 : j-b≤200 := (edge_length_le_heavy w s he0).trans hc
  have h1 : k-j≤200 := (edge_length_le_heavy w s he1).trans hc
  have h0r : ((j-b:ℕ):ℝ)≤200 := by exact_mod_cast h0
  have h1r : ((k-j:ℕ):ℝ)≤200 := by exact_mod_cast h1
  exact actual_pair_of_local_spans w ha hd hi s he0 he1 hb hj hk
    (by linarith only [hb,h0r]) (by linarith only [hb,h1r]) ha0 ha1lo ha1hi ha2

#print axioms checked
#print axioms point_bound
#print axioms actual_pair_of_local_spans
#print axioms actual_pair
end
end CollatzConjecture.Minima181CoupledCuts
