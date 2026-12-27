import Collatz.Community.Ledger.CollatzSameClockFirstHit
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314Ray29Seam

open CoefficientForms (shortcut)
open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run First)
open Row314CriticalOriginal (old L)
open Row314RayFirstFailureCriteria (Goals)

def buyerIndex (u : ℕ) := 228101993079521905336 + 3^43*u
def donorIndex (u : ℕ) := 205094886359985738560 + 295147905179352825856*u
def unit (m : ℕ) := 36609460927 + 21743271936*m
def frontier (m : ℕ) := 751455903314 + 446308403328*m

private theorem step_eq (x : ℕ) : shortcut x=(if x%2=0 then x/2 else (3*x+1)/2) := rfl
private theorem physical_eq (x : ℕ) : shortcutStep x=(if Even x then x/2 else (3*x+1)/2) := rfl
private theorem next (h x : ℕ) : run (h+1) x=shortcut (run h x) := rfl
private theorem buyer_eq (t : ℕ) : ray29 t=5004055690642+2972033482752*t := rfl

private theorem run_add (a b x : ℕ) : run (a+b) x = run b (run a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg shortcut ih

private theorem iterate_eq (h n : ℕ) : run h n=shortcutStep^[h] n := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [next,ih,Function.iterate_succ_apply']
    simp only [step_eq,physical_eq,Nat.even_iff]

private theorem affine (h n k : ℕ) :
    run h (n+2^h*k)=run h n+shortcutSlope h n*k := by
  rw [iterate_eq,shortcutIterate_add_pow,←iterate_eq]

private theorem lower_form (u : ℕ) : ray29 (donorIndex u) =
    609548869403094074590531797007762+2^64*(47552535724032*u) := by
  rw [buyer_eq]; unfold donorIndex; ring

private theorem upper_form (u : ℕ) : 9*ray29 (donorIndex u)-1 =
    5485939824627846671314786173069857+2^64*(427972821516288*u) := by
  rw [lower_form]; omega

set_option maxRecDepth 6500 in
private theorem base_contacts :
    run 64 609548869403094074590531797007762=4959683664671634860626106911423 ∧
    shortcutSlope 64 609548869403094074590531797007762=3^36 ∧
    run 64 5485939824627846671314786173069857=4959683664671634860626106911423 ∧
    shortcutSlope 64 5485939824627846671314786173069857=3^34 ∧
    run 21 36609460927=751455903314 ∧ shortcutSlope 21 36609460927=3^16 ∧
    run 17 5004055690642=751455903314 ∧ shortcutSlope 17 5004055690642=3^9 := by
  decide +kernel

/-- Ordinary odd inputs among the first h steps of x. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => x%2 + oddCount h (shortcut x)

private theorem shift_step (x k : ℕ) :
    shortcut (x+2*k)=shortcut x+(1+2*(x%2))*k := by
  by_cases ev : x%2=0
  · have both : (x+2*k)%2=0 := by omega
    rw [step_eq,ite_eq_left both,step_eq,ite_eq_left ev,ev]
    omega
  · have both : (x+2*k)%2≠0 := by omega
    have odd : x%2=1 := by omega
    rw [step_eq,ite_eq_right both,step_eq,ite_eq_right ev,odd]
    omega

private theorem count_period (h x k : ℕ) : oddCount h (x+2^h*k) = oddCount h x := by
  induction h generalizing x k with
  | zero => rfl
  | succ h ih =>
    have split : 2^(h+1)*k=2*(2^h*k) := by rw [Nat.pow_succ]; ac_rfl
    rw [split,oddCount,oddCount,shift_step]
    have sameParity : (x+2*(2^h*k))%2=x%2 := by omega
    rw [sameParity,show (1+2*(x%2))*(2^h*k)=2^h*((1+2*(x%2))*k) by ac_rfl,ih]

set_option maxRecDepth 6500 in
private theorem section_base :
    run 24 609548869403094074590531797007762=173774561067822424343240337288533 ∧
    shortcutSlope 24 609548869403094074590531797007762=3^14 ∧
    run 24 5485939824627846671314786173069857=238373883494955314599780983935 ∧
    shortcutSlope 24 5485939824627846671314786173069857=3^6 ∧
    oddCount 40 173774561067822424343240337288533=22 ∧
    oddCount 40 238373883494955314599780983935=28 := by decide +kernel

/-- The forty steps from clock 24 to the specified unit use 22 and 28 odd inputs. -/
theorem section_profile (u : ℕ) : oddCount 40 (run 24 (ray29 (donorIndex u)))=22 ∧
    oddCount 40 (run 24 (9*ray29 (donorIndex u)-1))=28 := by
  obtain ⟨a,b,c,d,lo,hi⟩ := section_base
  have gain (k : ℕ) : 2^64*k=2^24*(2^40*k) := by ring
  rw [upper_form,lower_form,gain,gain,affine,affine,a,b,c,d]
  rw [show 3^14*(2^40*(47552535724032*u))=2^40*(3^14*47552535724032*u) by ring,
    show 3^6*(2^40*(427972821516288*u))=2^40*(3^6*427972821516288*u) by ring,
    count_period,count_period]
  exact ⟨lo,hi⟩

set_option maxRecDepth 6500 in
private theorem join_base :
    run 55 609548869403094074590531797007762=94050297641180631431132101431427 ∧
    shortcutSlope 55 609548869403094074590531797007762=3^33 ∧
    run 55 5485939824627846671314786173069857=282150892923541894293396304294282 ∧
    shortcutSlope 55 5485939824627846671314786173069857=3^32 ∧
    run 56 609548869403094074590531797007762=141075446461770947146698152147141 ∧
    shortcutSlope 56 609548869403094074590531797007762=3^34 ∧
    run 56 5485939824627846671314786173069857=141075446461770947146698152147141 ∧
    shortcutSlope 56 5485939824627846671314786173069857=3^32 := by decide +kernel

/-- The donor's two arms first coincide at clock 56, eight steps before the target unit. -/
theorem first_join (u : ℕ) : run 56 (ray29 (donorIndex u))=run 56 (9*ray29 (donorIndex u)-1) ∧
    ∀ h<56, run h (ray29 (donorIndex u))≠run h (9*ray29 (donorIndex u)-1) := by
  obtain ⟨a,b,c,d,e,f,g,j⟩ := join_base
  constructor
  · rw [upper_form,lower_form,show ∀ k : ℕ, 2^64*k=2^56*(256*k) by intro; ring,
      show ∀ k : ℕ, 2^64*k=2^56*(256*k) by intro; ring,affine,affine,e,f,g,j]
    ring
  · intro h early eqn
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show h≤55 by omega)
    have prev : run 55 (ray29 (donorIndex u))=run 55 (9*ray29 (donorIndex u)-1) := by
      rw [hr,run_add,run_add,eqn]
    have gain (k : ℕ) : 2^64*k=2^55*(512*k) := by ring
    rw [upper_form,lower_form,gain,gain,affine,affine,a,b,c,d] at prev
    omega

/-- Both arms of the earlier physical ray enter the specified buyer's unit. -/
theorem donor_contacts (u : ℕ) :
    run 64 (ray29 (donorIndex u))=unit (buyerIndex u) ∧
    run 64 (9*ray29 (donorIndex u)-1)=unit (buyerIndex u) := by
  obtain ⟨lo,ls,up,us,_⟩ := base_contacts
  constructor
  · rw [lower_form,affine,lo,ls]; unfold unit buyerIndex; ring
  · rw [upper_form,affine,up,us]; unfold unit buyerIndex; ring

/-- The same 21 versus 17 clock continuation is valid at every buyer index. -/
theorem continuation (m : ℕ) : run 21 (unit m)=frontier m ∧ run 17 (ray29 m)=frontier m := by
  obtain ⟨_,_,_,_,a,b,c,d⟩ := base_contacts
  constructor
  · rw [show unit m=36609460927+2^21*(10368*m) by unfold unit; ring,affine,a,b]
    unfold frontier; ring
  · rw [buyer_eq,show 2972033482752*m=2^17*(22674816*m) by ring,affine,c,d]
    unfold frontier; ring

theorem clocks (u : ℕ) :
    run 85 (ray29 (donorIndex u))=frontier (buyerIndex u) ∧
    run 85 (9*ray29 (donorIndex u)-1)=frontier (buyerIndex u) ∧
    run 17 (ray29 (buyerIndex u))=frontier (buyerIndex u) := by
  obtain ⟨a,b⟩ := donor_contacts u
  obtain ⟨c,d⟩ := continuation (buyerIndex u)
  rw [show 85=64+21 by decide,run_add,run_add,a,b,c]
  exact ⟨rfl,rfl,d⟩

theorem earlier (u : ℕ) : donorIndex u<buyerIndex u := by
  unfold donorIndex buyerIndex
  omega

theorem cheaper (u : ℕ) : old (ray29 (donorIndex u)) < old (ray29 (buyerIndex u)) := by
  have ps : old (ray29 (donorIndex u))=L*ray29 (donorIndex u) := Row314UnitContacts.price29 _
  have pm : old (ray29 (buyerIndex u))=L*ray29 (buyerIndex u) := Row314UnitContacts.price29 _
  rw [ps,pm,buyer_eq,buyer_eq]
  have := earlier u
  apply Nat.mul_lt_mul_of_pos_left _ Row314CriticalOriginal.lp
  omega

private theorem transport (x h : ℕ) : ReachesOne x ↔ ReachesOne (run h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [next]
    have step := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant (run h x)
    simpa only [step_eq,physical_eq,Nat.even_iff] using ih.trans step

theorem equivalent (u : ℕ) : ReachesOne (ray29 (buyerIndex u)) ↔
    ReachesOne (ray29 (donorIndex u)) := by
  obtain ⟨a,_,b⟩ := clocks u
  exact ((transport _ 17).trans (b ▸ Iff.rfl)).trans (a ▸ (transport _ 85).symm)

theorem exclude_first (u : ℕ)
    (prior : ∀ s < buyerIndex u, ReachesOne (ray29 s)) : ReachesOne (ray29 (buyerIndex u)) :=
  (equivalent u).mpr (prior _ (earlier u))

/-- Removing this whole residue from the original lower-ray test preserves both goals. -/
theorem goals_iff_outside : Goals ↔
    ∀ t, t%3^43 ≠ 228101993079521905336 → ReachesOne (ray29 t) := by
  rw [Row314RayFirstFailureCriteria.ray29]
  change (∀ t, ReachesOne (ray29 t)) ↔ _
  constructor
  · exact fun all t _ => all t
  · intro outside t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases belongs : t%3^43 = 228101993079521905336
      · have decomp := Nat.mod_add_div t (3^43)
        rw [belongs] at decomp
        change buyerIndex (t/3^43)=t at decomp
        exact decomp ▸ exclude_first (t/3^43) (by rw [decomp]; exact ih)
      · exact outside t belongs

private theorem small {x : ℕ} (hx : x ≤ 2) (h : ℕ) : run h x ≤ 2 := by
  induction h with
  | zero => exact hx
  | succ h ih => rw [next,step_eq]; split <;> omega

private theorem past {x k h : ℕ} (above : 2<run k x) (hit : First x h) : k≤h := by
  by_contra! early
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le early.le
  rw [run_add,hit.1] at above
  exact Nat.not_lt_of_ge (small (by decide : 1 ≤ 2) j) above

private theorem first_tail {x k r : ℕ} (above : 2<run k x) :
    First x (k+r) ↔ First (run k x) r := by
  constructor
  · intro hit
    refine ⟨(run_add k r x).symm.trans hit.1,?_⟩
    intro i hi
    rw [←run_add]
    exact hit.2 _ (by omega)
  · exact CollatzSameClockFirstHit.prepend above

private theorem shift_hit {m s v : ℕ} (m17 : run 17 m=v) (s85 : run 85 s=v) (live : 2<v) (h : ℕ) :
    First m h ↔ First s (h+68) := by
  have hm : 2<run 17 m := m17 ▸ live
  have hs : 2<run 85 s := s85 ▸ live
  by_cases late : 17≤h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [show 17+r+68=85+r by omega, first_tail hm,first_tail hs,m17,s85]
  · constructor
    · intro hit; exact False.elim (late (past hm hit))
    · intro hit; have := past hs hit; omega

/-- The earlier donor takes exactly 68 more steps to its first hit of 1. -/
theorem duration (u h : ℕ) :
    (First (ray29 (buyerIndex u)) h ↔ First (ray29 (donorIndex u)) (h+68)) ∧
    (First (ray29 (buyerIndex u)) h ↔ First (9*ray29 (donorIndex u)-1) (h+68)) := by
  obtain ⟨a,b,c⟩ := clocks u
  have live : 2<frontier (buyerIndex u) := by unfold frontier; omega
  exact ⟨shift_hit c a live h,shift_hit c b live h⟩

end CollatzConjecture.Row314Ray29Seam
