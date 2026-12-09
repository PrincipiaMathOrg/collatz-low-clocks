import Collatz.Community.Ledger.HV18EvertseArithmetic

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds List

def lastA : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(_,a)] => a
  | _::z::r => lastA (z::r)

theorem lastA_le_costs (r : List (ℕ × ℕ)) :
    lastA r ≤ tcost r ∧ lastA r ≤ dcost r := by
  induction r with
  | nil => simp [lastA,tcost,dcost]
  | cons z r ih =>
    rcases z with ⟨b,a⟩
    cases r <;> simp only [lastA,tcost,dcost] at * <;> omega

theorem lastY_mem (p : ℕ) {r : List (ℕ × ℕ)} (hr : r ≠ []) :
    (2:ℤ)^(p+(dcost r-lastA r))*3^lastA r ∈ units p r := by
  induction r generalizing p with
  | nil => contradiction
  | cons z r ih =>
    rcases z with ⟨b,a⟩
    cases r with
    | nil => simp [units,lastA,dcost,tcost]
    | cons z s =>
      have hh := ih (p+3*b+a) (by simp)
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      have hd : dcost ((b,a)::z::s)-lastA ((b,a)::z::s) =
          3*b+a+(dcost (z::s)-lastA (z::s)) := by
        have := (lastA_le_costs (z::s)).2
        change 3*b+a+dcost (z::s)-lastA (z::s) = _
        omega
      change (2:ℤ)^(p+(dcost ((b,a)::z::s)-lastA (z::s)))*3^lastA (z::s) ∈ _
      have hd' : dcost ((b,a)::z::s)-lastA (z::s) =
          3*b+a+(dcost (z::s)-lastA (z::s)) := hd
      rw [hd']
      simpa only [Nat.add_assoc] using hh

theorem source_binary_dvd {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) : 2^a ∣ w := by
  obtain ⟨v,ha,_⟩ := path_append_split h
  have he := path_A_run_eq ha
  exact (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    ⟨v,he.symm⟩

theorem terminal_A_path {r : List (ℕ × ℕ)} {w u : ℕ} (h : Path (body r) w u) :
    ∃ v, Path (List.replicate (lastA r) A) v u := by
  induction r generalizing w with
  | nil => exact ⟨u,.nil u⟩
  | cons z r ih =>
    rcases z with ⟨b,a⟩
    obtain ⟨v,hb,ht⟩ := path_append_split (show Path
      (List.replicate b B ++ (List.replicate a A ++ body r)) w u by
      simpa only [body,List.append_assoc] using h)
    obtain ⟨x,ha,hr⟩ := path_append_split ht
    cases r with
    | nil => cases hr; exact ⟨v,ha⟩
    | cons z s => exact ih hr

theorem target_ternary_dvd {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) : 3^lastA r ∣ u := by
  obtain ⟨v,_,hr⟩ := path_append_split h
  obtain ⟨x,hx⟩ := terminal_A_path hr
  have he := path_A_run_eq hx
  exact (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    ⟨x,he⟩

theorem common_smooth_dvd (a : ℕ) {r : List (ℕ × ℕ)} (hr : r ≠ []) (w u : ℕ) :
    common (equation a r w u) ∣ 2^a*3^lastA r := by
  have hfirst : -((2:ℤ)^a*3^tcost r) ∈ equation a r w u := by
    cases r with
    | nil => contradiction
    | cons z r => rcases z with ⟨b,c⟩; simp [equation,units,tcost]
  have hlast : (2:ℤ)^(a+(dcost r-lastA r))*3^lastA r ∈ equation a r w u :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (lastY_mem a hr))
  have h1 : common (equation a r w u) ∣ 2^a*3^tcost r := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using common_dvd hfirst
  have h2 : common (equation a r w u) ∣ 2^(a+(dcost r-lastA r))*3^lastA r := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using common_dvd hlast
  have ht := (lastA_le_costs r).1
  have he1 : 2^a*3^tcost r = (2^a*3^lastA r)*3^(tcost r-lastA r) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht,pow_add]
    ring
  have he2 : 2^(a+(dcost r-lastA r))*3^lastA r =
      (2^a*3^lastA r)*2^(dcost r-lastA r) := by rw [pow_add]; ring
  rw [he1] at h1
  rw [he2] at h2
  have hg := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left] at hg
  have hc : Nat.gcd (3^(tcost r-lastA r)) (2^(dcost r-lastA r)) = 1 :=
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).gcd_eq_one
  simpa only [hc,mul_one] using hg

theorem units_freeProduct (p : ℕ) (r : List (ℕ × ℕ)) :
    freeProduct (units p r) = 1 := by
  induction r generalizing p with
  | nil => rfl
  | cons z r ih =>
    rcases z with ⟨b,a⟩
    simp only [units,freeProduct,List.map_cons,List.prod_cons]
    have h1 : sixFree (-((2:ℤ)^p*3^(2*b+a+tcost r))) = 1 := by
      simp [sixFree,Int.natAbs_mul,Int.natAbs_pow,core_mul]
    have h2 : sixFree ((2:ℤ)^(p+3*b)*3^(a+tcost r)) = 1 := by
      simp [sixFree,Int.natAbs_mul,Int.natAbs_pow,core_mul]
    rw [h1,h2]
    simpa [freeProduct] using ih (p+3*b+a)

theorem equation_freeProduct (a : ℕ) (r : List (ℕ × ℕ)) (w u : ℕ) :
    freeProduct (equation a r w u) = core w * core u := by
  simp only [equation,freeProduct,List.map_cons,List.prod_cons,List.map_append,
    List.prod_append,List.map_nil,List.prod_nil,mul_one]
  change (sixFree (-((3:ℤ)^(a+tcost r)*w)) *
    freeProduct (units a r))*sixFree ((2:ℤ)^(a+dcost r)*u) = _
  rw [units_freeProduct]
  simp [sixFree,Int.natAbs_mul,Int.natAbs_pow,core_mul]

theorem core_binary_bound {a n : ℕ} (h : 2^a ∣ n) : 2^a*core n ≤ n := by
  obtain ⟨v,rfl⟩ := h
  rw [core_mul,core_two_pow,one_mul]
  exact Nat.mul_le_mul_left _ (core_le v)

theorem core_ternary_bound {a n : ℕ} (h : 3^a ∣ n) : 3^a*core n ≤ n := by
  obtain ⟨v,rfl⟩ := h
  rw [core_mul,core_three_pow,one_mul]
  exact Nat.mul_le_mul_left _ (core_le v)

theorem units_height (p : ℕ) (r : List (ℕ × ℕ)) :
    ∀ z ∈ units p r, z.natAbs ≤ 2^p*3^tcost r := by
  induction r generalizing p with
  | nil => simp [units]
  | cons z r ih =>
    rcases z with ⟨b,a⟩
    intro z hz
    simp only [units,List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · simp [Int.natAbs_mul,Int.natAbs_pow,tcost]
    · simp only [Int.natAbs_mul,Int.natAbs_pow]
      norm_num
      have hp : (8:ℕ)^b ≤ 9^b := Nat.pow_le_pow_left (by decide) b
      have he : 2^(p+3*b)*3^(a+tcost r) ≤ 2^p*3^(2*b+a+tcost r) := by
        simp only [pow_add,pow_mul]
        norm_num
        simpa only [Nat.mul_assoc] using
          Nat.mul_le_mul_right (3^a*3^tcost r) (Nat.mul_le_mul_left (2^p) hp)
      exact he
    · have hi := ih (p+3*b+a) z hz
      have hp : (8:ℕ)^b * 2^a ≤ 9^b * 3^a :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) b)
          (Nat.pow_le_pow_left (by decide) a)
      apply hi.trans
      simp only [tcost,pow_add,pow_mul]
      norm_num
      calc
        _ = 2^p*(8^b*2^a)*3^tcost r := by ring
        _ ≤ 2^p*(9^b*3^a)*3^tcost r := by gcongr
        _ = _ := by ring

theorem equation_height {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) :
    height (equation a r w u) ≤ 3^(a+dcost r)*(w+1) := by
  have hu := path_upper h
  rw [(word_costs a r).1,(word_costs a r).2] at hu
  have hunit : 2^a*3^tcost r ≤ 3^(a+tcost r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) a)
  have ht : 3^(a+tcost r)*(w+1) ≤ 3^(a+dcost r)*(w+1) := by
    gcongr
    exact tcost_le_dcost r
  apply height_bound
  intro z hz
  simp only [equation,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl | hz) | rfl
  · simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    exact (Nat.mul_le_mul_left _ (Nat.le_succ w)).trans ht
  · exact ((units_height _ _ _ hz).trans hunit).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans ht)
  · simp only [Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    exact (Nat.mul_le_mul_left _ (Nat.le_succ u)).trans (hu.trans ht)

theorem equation_nonzero {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (hw : 0 < w) : ∃ z ∈ equation a r w u, z ≠ 0 := by
  refine ⟨-((3:ℤ)^(a+tcost r)*w),List.mem_cons_self,?_⟩
  have hw' : (0:ℤ) < w := by exact_mod_cast hw
  have hp : (0:ℤ) < 3^(a+tcost r)*(w:ℤ) := by positivity
  omega

/-- All the Diophantine height estimates are constructed from the actual path;
none is an extra certificate hypothesis in the eventual survival theorem. -/
theorem path_primitive_bounds {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) (hw : 0 < w) (hr : r ≠ []) (hv : Valid r) :
    let L := primitive (equation a r w u)
    L.length = 2*r.length+2 ∧ Indecomposable L ∧ common L = 1 ∧
    freeProduct L * 2^(a+dcost r) ≤ w * height L ∧
    2^(a+dcost r) ≤ w * height L ∧
    height L ≤ 3^(a+dcost r)*(w+1) := by
  dsimp only
  let R := equation a r w u
  let g := common R
  let f := 2^a*3^lastA r
  let L := primitive R
  let q := 2^(a+dcost r)
  let H := height L
  let P := freeProduct L
  have hn : ∃ z ∈ R, z ≠ 0 := equation_nonzero hw
  have hg : 0 < g := common_pos hn
  have hf : 0 < f := by dsimp [f]; positivity
  have hu : 0 < u := hw.trans_le (path_le h)
  have hgd : g ∣ f := common_smooth_dvd a hr w u
  have hgf : g ≤ f := Nat.le_of_dvd hf hgd
  have h2w := source_binary_dvd h
  have h3u := target_ternary_dvd h
  have hcw := core_binary_bound h2w
  have hcu := core_ternary_bound h3u
  have hP : P = core w * core u := by
    dsimp [P,L,R]
    rw [primitive_freeProduct (core_smooth hgd),equation_freeProduct]
  have hPf : P*f ≤ w*u := by
    rw [hP]
    calc
      _ = (2^a*core w)*(3^lastA r*core u) := by dsimp [f]; ring
      _ ≤ w*u := Nat.mul_le_mul hcw hcu
  have hfw : f ≤ w*u := Nat.mul_le_mul
    (Nat.le_of_dvd hw h2w) (Nat.le_of_dvd hu h3u)
  have hEnd : q*u ≤ g*H := by
    let E : ℤ := (2:ℤ)^(a+dcost r)*u
    have hE : E ∈ R := List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [E]))
    have he : g*(E/(g:ℤ)).natAbs = q*u := by
      have hh := congrArg Int.natAbs (Int.mul_ediv_cancel' (common_dvd_int hE))
      simpa [g,E,q,Int.natAbs_mul,Int.natAbs_pow] using hh
    rw [← he]
    exact Nat.mul_le_mul_left g (le_height (List.mem_map.mpr ⟨E,hE,rfl⟩))
  have hPq : P*q ≤ w*H := by
    have hh : f*(P*q) ≤ f*(w*H) := by
      calc
        _ = (P*f)*q := by ring
        _ ≤ (w*u)*q := Nat.mul_le_mul_right _ hPf
        _ = w*(q*u) := by ring
        _ ≤ w*(g*H) := Nat.mul_le_mul_left w hEnd
        _ ≤ w*(f*H) := by gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hh hf
  have hq : q ≤ w*H := by
    have hh : u*q ≤ u*(w*H) := by
      calc
        _ = q*u := by ring
        _ ≤ g*H := hEnd
        _ ≤ f*H := Nat.mul_le_mul_right H hgf
        _ ≤ (w*u)*H := Nat.mul_le_mul_right H hfw
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hh hu
  exact ⟨by simp [primitive],
    primitive_indecomposable (equation_indecomposable h hw hv) hn,
    primitive_common hn,hPq,hq,
    (primitive_height_le R).trans (equation_height h)⟩

end CollatzConjecture.HV18RunCarry
