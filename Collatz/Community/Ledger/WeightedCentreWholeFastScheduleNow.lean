import Collatz.Community.Ledger.WeightedCentreWholeFastRawCashNow
import Collatz.Community.Ledger.WeightedCentreRawScheduleNow

namespace CollatzConjecture.WeightedCentreWholeFastScheduleNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreRawCashCompilerNow (Terminal)
open WeightedCentreWholeFastRawCashNow
open WeightedCentreRawScheduleNow
open WeightedCentreNegativeTerminalNow (Eupper)
set_option maxHeartbeats 8000000

/-- Choose the coordinatewise least sufficient repetition counts, then
lift the entire live-one raw valuation cylinder. No trajectory search. -/
theorem choose_live_one {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i,P.y i=P.x i+3) (hf : ∀ i,0<f i) (hg : ∀ i,g i=9*f i-1)
    (r : Bool) (L H dL dU : ℕ) (menu : Terminal r L H) :
    ∃ n u j : ℕ, 2≤n ∧ 2≤u ∧ j<3^(max (2*n) u) ∧
      (∀ v : ℕ, 3^(max (2*n) u)∣2*P.x (j+3^(max (2*n) u)*v)+7) ∧
      ∀ v : ℕ, Receipt r (f (j+3^(max (2*n) u)*v)) (J+1+3*n+H) (J+1+u+H) dL dU := by
  let K := Eupper r+L
  obtain ⟨n,u,hn,hu,cl,cu,ord,_⟩ := least_schedule
    (2^(dL+K+J+1)) (3^(q+2)) (2^(dU+K+J+1)) (3^(q+2))
    1 (2^(L+1)) 8 9 2 3 6 2
    (by decide) (by decide) (by decide) (by decide) (by positivity)
    (by positivity) (by decide) (by decide) (by decide)
  let R := max (2*n) u
  have cashL : 2^(dL+(Eupper r+L)+(J+1+3*n))<3^(q+2+2*n) := by
    unfold Cash at cl
    change 2^(dL+K+(J+1+3*n))<3^(q+2+2*n)
    rw [show dL+K+(J+1+3*n)=dL+K+J+1+3*n by omega,pow_add,pow_mul,
      pow_add (3:ℕ) (q+2) (2*n),pow_mul (3:ℕ) 2 n]
    norm_num
    exact cl
  have cashU : 2^(dU+(Eupper r+L)+(J+1+u))<3^(q+2+u) := by
    unfold Cash at cu
    change 2^(dU+K+(J+1+u))<3^(q+2+u)
    rw [show dU+K+(J+1+u)=dU+K+J+1+u by omega,pow_add,pow_add (3:ℕ) (q+2) u]
    exact cu
  have order : 2^(L+1)*2^u*3^(2*n)≤2^(3*n)*3^u := by
    unfold Order at ord
    rw [pow_mul,pow_mul]
    norm_num at ord ⊢
    exact ord
  obtain ⟨j,hj,hraw,hj'⟩ := whole_short_fixed P hDiff hf hg r L H dL dU n u R menu
    hn hu (le_max_left _ _) (le_max_right _ _) cashL cashU order
  exact ⟨n,u,j,hn,hu,hj,hraw,hj'⟩

/-- Both arms use the fixed point on the second live child. -/
theorem choose_live_two {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q (J+2) f g)
    (hDiff : ∀ i,P.y i=P.x i+3) (hfour : ∀ i,4∣P.x i)
    (hf : ∀ i,0<f i) (hg : ∀ i,g i=9*f i-1)
    (r : Bool) (L H dL dU : ℕ) (menu : Terminal r L H) :
    ∃ n u j : ℕ, 2≤n ∧ 2≤u ∧ j<3^(max n u) ∧
      (∀ v : ℕ, 3^(max n u)∣P.x (j+3^(max n u)*v)+4) ∧
      ∀ v : ℕ, Receipt r (f (j+3^(max n u)*v)) (J+n+H) (J+2+u+H) dL dU := by
  let K := Eupper r+L
  obtain ⟨n,u,hn,hu,cl,cu,ord,_⟩ := least_schedule
    (2^(dL+K+J)) (3^(q+2)) (2^(dU+K+J+2)) (3^(q+2))
    1 (2^(L+1)*4) 2 3 2 3 2 2
    (by decide) (by decide) (by decide) (by decide) (by positivity)
    (by positivity) (by decide) (by decide) (by decide)
  let R := max n u
  have cashL : 2^(dL+(Eupper r+L)+(J+n))<3^(q+2+n) := by
    unfold Cash at cl
    change 2^(dL+K+(J+n))<3^(q+2+n)
    rw [show dL+K+(J+n)=dL+K+J+n by omega,pow_add,pow_add (3:ℕ) (q+2) n]
    exact cl
  have cashU : 2^(dU+(Eupper r+L)+(J+2+u))<3^(q+2+u) := by
    unfold Cash at cu
    change 2^(dU+K+(J+2+u))<3^(q+2+u)
    rw [show dU+K+(J+2+u)=dU+K+J+2+u by omega,pow_add,pow_add (3:ℕ) (q+2) u]
    exact cu
  have order : 2^(L+1)*(4*2^u)*3^n≤2^n*3^u := by
    unfold Order at ord
    simpa only [one_mul,mul_assoc] using ord
  obtain ⟨j,hj,hraw,hj'⟩ := whole_fixed_fixed P hDiff hfour hf hg r L H dL dU n u R menu
    hn hu (le_max_left _ _) (le_max_right _ _) cashL cashU order
  exact ⟨n,u,j,hn,hu,hj,hraw,hj'⟩

/-- Third-child forward reentry jointly chooses the faster fixed lower
and short upper repetitions, using the distinct exact count credits. -/
theorem choose_third {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q (J+5) f g)
    (hDiff : ∀ i,P.y i=P.x i+3) (h32 : ∀ i,P.x i%32=24)
    (hf : ∀ i,0<f i) (hg : ∀ i,g i=9*f i-1)
    (r : Bool) (L H dL dU : ℕ) (menu : Terminal r L H) :
    ∃ n u j : ℕ, 2≤n ∧ 2≤u ∧ j<3^(max 1 (max (n-2) (2*u-1))) ∧
      (∀ v : ℕ, 3^(max 1 (max (n-2) (2*u-1)))∣2*P.x (j+3^(max 1 (max (n-2) (2*u-1)))*v)+9) ∧
      ∀ v : ℕ, Receipt r (f (j+3^(max 1 (max (n-2) (2*u-1)))*v))
        (J+6+n+H) (J+6+3*u+H) dL dU := by
  let K := Eupper r+L
  obtain ⟨n,u,hn,hu,cl,cu,ord,_⟩ := least_schedule
    (2^(dL+K+J+6)) (3^q) (2^(dU+K+J+6)) (3^(q+1))
    9 (2^(L+1)*3) 2 3 8 9 2 6
    (by decide) (by decide) (by decide) (by decide) (by positivity)
    (by positivity) (by decide) (by decide) (by decide)
  let R := max 1 (max (n-2) (2*u-1))
  have cashL : 2^(dL+(Eupper r+L)+(J+6+n))<3^(q+n) := by
    unfold Cash at cl
    change 2^(dL+K+(J+6+n))<3^(q+n)
    rw [show dL+K+(J+6+n)=dL+K+J+6+n by omega,pow_add,pow_add (3:ℕ) q n]
    exact cl
  have cashU : 2^(dU+(Eupper r+L)+(J+6+3*u))<3^(q+1+2*u) := by
    unfold Cash at cu
    change 2^(dU+K+(J+6+3*u))<3^(q+1+2*u)
    rw [show dU+K+(J+6+3*u)=dU+K+J+6+3*u by omega,pow_add,pow_mul,
      pow_add (3:ℕ) (q+1) (2*u),pow_mul (3:ℕ) 2 u]
    norm_num
    exact cu
  have order : 2^(L+1)*(3*2^(3*u))*3^n≤(9*2^n)*3^(2*u) := by
    unfold Order at ord
    rw [pow_mul,pow_mul]
    norm_num at ord ⊢
    simpa only [mul_assoc] using ord
  have hRn : n≤R+2 := by
    have h := (le_max_left (n-2) (2*u-1)).trans (le_max_right 1 _)
    change n-2≤R at h
    omega
  have hRu : 2*u≤R+1 := by
    have h := (le_max_right (n-2) (2*u-1)).trans (le_max_right 1 _)
    change 2*u-1≤R at h
    omega
  obtain ⟨j,hj,hraw,hj'⟩ := whole_third_fast P hDiff h32 hf hg r L H dL dU n u R menu
    hn hu hRn hRu cashL cashU order
  exact ⟨n,u,j,hn,hu,hj,hraw,hj'⟩

#print axioms choose_live_one
#print axioms choose_live_two
#print axioms choose_third
end CollatzConjecture.WeightedCentreWholeFastScheduleNow
