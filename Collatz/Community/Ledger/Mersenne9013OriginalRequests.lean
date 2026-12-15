import Collatz.Community.Ledger.Mersenne9013SourceDrops


namespace CollatzConjecture.Mersenne9013Sources
open TriplingMersenneSupport TriplingOneFamilySparseRequests

def ray (n s k d : ℕ) : RequestRay := ⟨n,s,10+144*k,144*d⟩
def targetRay := ray 880639 497664 1761279 995328
def rA := ray 615 576 1 1
def rB := ray 28532671 17915904 846367 531441
def rC := ray 34504639 17915904 1023514 531441

def possible (r : RequestRay) : Bool :=
  let v := 59049*r.parentBase+8802998
  let s := 59049*r.parentStride
  decide (v % Nat.gcd s (2^64)=0 ∧ v % Nat.gcd s (3^14)=(2^23*3378688) % Nat.gcd s (3^14))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
theorem row_mem : targetRay ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨chunks[218]'(by decide +kernel),List.getElem_mem _,by decide +kernel⟩


abbrev ell (t : ℕ) := (2^19*X t-587093)/3^12
abbrev helper (t : ℕ) := 10+144*ell t
abbrev parent9013 (t : ℕ) := 10+144*(X t-1)

theorem ell_equation (t : ℕ) : 3^12*ell t+587093=2^19*X t := by
  have res : Nat.ModEq (3^12) 587093 (2^19*X t) :=
    (by decide : Nat.ModEq (3^12) 587093 (2^19*3378688)).trans
      (((mod_X t).of_dvd (by decide : 3^12 ∣ 3^14)).symm.mul_left (2^19))
  have large := X_large t
  have div := (Nat.modEq_iff_dvd' (show 587093 ≤ 2^19*X t by omega)).mp res
  have back := Nat.mul_div_cancel' div
  unfold ell; omega

theorem actual_request (t : ℕ) : S (parent9013 t) := by
  obtain ⟨v,src,parentEq⟩ := source_ray t
  have p : parent targetRay v=parent9013 t := by
    change 10+144*1761279+144*995328*v=10+144*(X t-1)
    rw [parentEq]; ring
  have n : source targetRay v=2^(J t)-1 := src.symm
  unfold S; rw [←p]
  apply sparse_of_request row_mem (by decide)
  · rw [p]; unfold parent9013; omega
  · rw [n]; exact TriplingMersenneSurvival.survives _

theorem original_sources_of_filter (paper_filter : paperRequests.filter possible = [rA,rB,rC]) (t : ℕ) (r : RequestRay) (mem : r ∈ paperRequests)
    (u : ℕ) (par : parent r u=helper t) : r=rA ∨ r=rB ∨ r=rC := by
  have eq := ell_equation t
  have phys : 59049*helper t+8802998=2^23*X t := by unfold helper; omega
  have pr := ray_residues r t u _ phys par
  have pass : possible r=true := decide_eq_true pr
  have filt := List.mem_filter.mpr ⟨mem,pass⟩
  rw [paper_filter] at filt
  simpa using filt

private theorem priceRow0 (e x u : ℕ) (large : 2^64 ≤ x)
    (eq : 3^12*e+587093=2^19*x) (par : 10+144*1+144*1*u=10+144*e) :
    3^12*(1+1*u)+587093=2^19*x ∧ 2^27 ≤ 615+576*u := by
  have coord : 1+1*u=e := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 144)
    apply Nat.add_left_cancel (n := 10)
    convert par using 1; ring
  refine ⟨by rwa [coord],?_⟩
  have minX := Nat.mul_le_mul_left (2^19) large
  have mine : 10000000 ≤ e := by
    by_contra! small
    have mx := Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 3^12)
    clear par coord large
    omega
  clear eq large minX par
  omega

private theorem priceRow1 (e x u : ℕ) (large : 2^64 ≤ x)
    (eq : 3^12*e+587093=2^19*x) (par : 10+144*846367+144*531441*u=10+144*e) :
    3^12*(846367+531441*u)+587093=2^19*x ∧ 2^26 ≤ 28532671+17915904*u := by
  have coord : 846367+531441*u=e := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 144)
    apply Nat.add_left_cancel (n := 10)
    convert par using 1; ring
  refine ⟨by rwa [coord],?_⟩
  have minX := Nat.mul_le_mul_left (2^19) large
  have mine : 10000000 ≤ e := by
    by_contra! small
    have mx := Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 3^12)
    clear par coord large
    omega
  clear eq large minX par
  omega

private theorem priceRow2 (e x u : ℕ) (large : 2^64 ≤ x)
    (eq : 3^12*e+587093=2^19*x) (par : 10+144*1023514+144*531441*u=10+144*e) :
    3^12*(1023514+531441*u)+587093=2^19*x ∧ 2^26 ≤ 34504639+17915904*u := by
  have coord : 1023514+531441*u=e := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 144)
    apply Nat.add_left_cancel (n := 10)
    convert par using 1; ring
  refine ⟨by rwa [coord],?_⟩
  have minX := Nat.mul_le_mul_left (2^19) large
  have mine : 10000000 ≤ e := by
    by_contra! small
    have mx := Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 3^12)
    clear par coord large
    omega
  clear eq large minX par
  omega

theorem helper_outside_of_filter (paper_filter : paperRequests.filter possible = [rA,rB,rC]) (t : ℕ) : ¬S (helper t) := by
  intro supp
  obtain ⟨r,mem,u,_,par,_,live⟩ := sparse_iff.mp supp
  have xg := X_large t
  have equation := ell_equation t
  have dead : drops (source r u) (Nat.size (source r u)) (source r u)=true := by
    rcases original_sources_of_filter paper_filter t r mem u par with rfl|rfl|rfl
    · have h := priceRow0 _ _ _ xg equation par
      exact yields_drop _ 27 h.2 (first_A t u (by simpa only [one_mul] using h.1)).2
    · have h := priceRow1 _ _ _ xg equation par
      exact yields_drop _ 26 h.2 (first_B t u (by simpa only [one_mul] using h.1)).2
    · have h := priceRow2 _ _ _ xg equation par
      exact yields_drop _ 26 h.2 (first_C t u (by simpa only [one_mul] using h.1)).2
  exact Bool.noConfusion (dead.symm.trans live)

private theorem costs (x e : ℕ) (eq : 3^12*e+587093=2^19*x) (large : 2^64 ≤ x) :
    10+144*e < 10+144*(x-1) ∧ 10+144*(x-1) < 9*196609*(10+144*e) := by omega

theorem tariff_of_filter (paper_filter : paperRequests.filter possible = [rA,rB,rC]) (t : ℕ) :
    helper t < parent9013 t ∧ ¬S (helper t) ∧ parent9013 t < 9*196609*helper t := by
  have xg := X_large t
  have eq := ell_equation t
  exact ⟨(costs _ _ eq xg).1,helper_outside_of_filter paper_filter t,(costs _ _ eq xg).2⟩

end CollatzConjecture.Mersenne9013Sources
