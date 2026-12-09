import Collatz.Community.Ledger.HV18RunCarry

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds List

/-- Every nonempty sublist has nonzero sum. Positions, including repetitions,
are retained by `Sublist`. -/
def NoZeroSublist (L : List ℤ) : Prop :=
  ∀ M, M <+ L → M ≠ [] → M.sum ≠ 0

theorem noZero_positive {L : List ℤ} (h : ∀ z ∈ L, 0 < z) : NoZeroSublist L := by
  intro M hm hn
  have hp : 0 < M.sum := List.sum_pos M (fun z hz => h z (hm.subset hz)) hn
  omega

theorem noZero_prepend {x : ℤ} {L : List ℤ} {e : ℕ}
    (hL : NoZeroSublist L) (hx : ¬(2:ℤ)^e ∣ x)
    (hd : ∀ z ∈ L, (2:ℤ)^e ∣ z) : NoZeroSublist (x::L) := by
  intro M hm hn hz
  rcases List.sublist_cons_iff.mp hm with hskip | ⟨N,hM,hN⟩
  · exact hL _ hskip hn hz
  · subst M
    have hdM : (2:ℤ)^e ∣ N.sum := List.dvd_sum (fun z hz => hd z (hN.subset hz))
    simp only [List.sum_cons] at hz
    exact hx (by simpa [show x = -N.sum by omega] using (dvd_neg.mpr hdM : (2:ℤ)^e ∣ -N.sum))

theorem two_power_exact (p q : ℕ) :
    ¬(2:ℤ)^(p+1) ∣ (2:ℤ)^p * 3^q := by
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (2:ℤ)^p ≠ 0)]
  intro h
  have ho : Odd ((3:ℤ)^q) := (by decide : Odd (3:ℤ)).pow
  exact (Int.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)

/-- Signed unit terms, in increasing order of their binary prefix cost. -/
def units (p : ℕ) : List (ℕ × ℕ) → List ℤ
  | [] => []
  | (b,a)::r =>
    -((2:ℤ)^p * 3^(2*b+a+tcost r)) ::
      ((2:ℤ)^(p+3*b) * 3^(a+tcost r)) :: units (p+3*b+a) r

theorem units_dvd (p : ℕ) (r : List (ℕ × ℕ)) :
    ∀ z ∈ units p r, (2:ℤ)^p ∣ z := by
  induction r generalizing p with
  | nil => simp [units]
  | cons x r ih =>
    rcases x with ⟨b,a⟩
    intro z hz
    simp only [units, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact dvd_neg.mpr (dvd_mul_right _ _)
    · exact (pow_dvd_pow _ (by omega : p ≤ p+3*b)).trans (dvd_mul_right _ _)
    · exact (pow_dvd_pow _ (by omega : p ≤ p+3*b+a)).trans (ih _ _ hz)

/-- The tail containing all signed unit terms and the positive final endpoint
has no zero subsum. The only possible final valuation tie has positive signs. -/
theorem units_noZero {r : List (ℕ × ℕ)} (hv : Valid r) (p : ℕ)
    {E : ℤ} (hE : 0 < E) (hdE : (2:ℤ)^(p+dcost r) ∣ E) :
    NoZeroSublist (units p r ++ [E]) := by
  induction r generalizing p with
  | nil => exact noZero_positive (by simpa [units] using hE)
  | cons x r ih =>
    rcases x with ⟨b,a⟩
    rcases hv with ⟨hb,ha,hr⟩
    have hEP : (2:ℤ)^(p+1) ∣ E :=
      (pow_dvd_pow _ (by simp only [dcost]; omega : p+1 ≤ p+dcost ((b,a)::r))).trans hdE
    have htail : NoZeroSublist
        (((2:ℤ)^(p+3*b)*3^(a+tcost r)) :: units (p+3*b+a) r ++ [E]) := by
      cases r with
      | nil =>
        apply noZero_positive
        intro z hz
        simp [units] at hz
        rcases hz with rfl | rfl
        · positivity
        · exact hE
      | cons z s =>
        have ha' : 0 < a := ha (by simp)
        apply noZero_prepend (ih hr (p+3*b+a) (by
          simpa only [dcost, Nat.add_assoc] using hdE))
          (two_power_exact (p+3*b) (a+tcost (z::s)))
        intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact (pow_dvd_pow _ (by omega : p+3*b+1 ≤ p+3*b+a)).trans
            (units_dvd _ _ _ hv)
        · exact (pow_dvd_pow _ (by simp only [dcost]; omega :
            p+3*b+1 ≤ p+dcost ((b,a)::z::s))).trans hdE
    change NoZeroSublist (-((2:ℤ)^p*3^(2*b+a+tcost r)) ::
      ((2:ℤ)^(p+3*b)*3^(a+tcost r)) :: units (p+3*b+a) r ++ [E])
    apply noZero_prepend htail (by simpa using two_power_exact p (2*b+a+tcost r))
    intro z hz
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | hz) | rfl
    · exact (pow_dvd_pow _ (by omega : p+1 ≤ p+3*b)).trans (dvd_mul_right _ _)
    · exact (pow_dvd_pow _ (by omega : p+1 ≤ p+3*b+a)).trans (units_dvd _ _ _ hz)
    · exact hEP

theorem sublist_complement {L M : List ℤ} (hm : M <+ L) :
    ∃ N, N <+ L ∧ L.sum = M.sum + N.sum ∧ L.length = M.length + N.length := by
  induction hm with
  | slnil => exact ⟨[],.slnil,by simp,by simp⟩
  | cons x h ih =>
    obtain ⟨N,hn,hs,hl⟩ := ih
    exact ⟨x::N,hn.cons_cons x,by simp only [List.sum_cons]; omega,
      by simp only [List.length_cons]; omega⟩
  | cons_cons x h ih =>
    obtain ⟨N,hn,hs,hl⟩ := ih
    exact ⟨N,hn.cons x,by simp only [List.sum_cons]; omega,
      by simp only [List.length_cons]; omega⟩

/-- All proper nonempty subfamilies have nonzero sum. -/
def Indecomposable (L : List ℤ) : Prop :=
  L.sum = 0 ∧ ∀ M, M <+ L → M.sum = 0 → M = [] ∨ M = L

theorem indecomposable_of_tail {x : ℤ} {L : List ℤ}
    (hs : (x::L).sum = 0) (hn : NoZeroSublist L) : Indecomposable (x::L) := by
  refine ⟨hs,?_⟩
  intro M hm hz
  rcases List.sublist_cons_iff.mp hm with hskip | ⟨N,hM,hN⟩
  · left
    by_contra hne
    exact hn _ hskip hne hz
  · right
    subst M
    obtain ⟨P,hP,hS,hLen⟩ := sublist_complement hN
    have hzero : P.sum = 0 := by simp only [List.sum_cons] at hs hz; omega
    have he : P = [] := by
      by_contra hne
      exact hn _ hP hne hzero
    have hNL : N = L := hN.eq_of_length (by simp only [he,List.length_nil] at hLen; omega)
    rw [hNL]

theorem units_sum (p : ℕ) (r : List (ℕ × ℕ)) :
    (units p r).sum = (ysum p r : ℤ) - xsum p r := by
  induction r generalizing p with
  | nil => simp [units,ysum,xsum,carries]
  | cons x r ih =>
    rcases x with ⟨b,a⟩
    simp only [units,List.sum_cons,ih,ysum,xsum,carries,List.map_cons,List.sum_cons]
    push_cast
    ring

def equation (a : ℕ) (r : List (ℕ × ℕ)) (w u : ℕ) : List ℤ :=
  -((3:ℤ)^(a+tcost r)*w) :: units a r ++ [(2:ℤ)^(a+dcost r)*u]

@[simp] theorem units_length (p : ℕ) (r : List (ℕ × ℕ)) :
    (units p r).length = 2*r.length := by
  induction r generalizing p with
  | nil => rfl
  | cons x r ih => rcases x with ⟨b,a⟩; simp only [units,List.length_cons,ih]; omega

@[simp] theorem equation_length (a : ℕ) (r : List (ℕ × ℕ)) (w u : ℕ) :
    (equation a r w u).length = 2*r.length+2 := by simp [equation]

theorem equation_sum {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) : (equation a r w u).sum = 0 := by
  have hc : (2:ℤ)^(a+dcost r)*u + ysum a r =
      (3:ℤ)^(a+tcost r)*w + xsum a r := by exact_mod_cast path_carry h
  simp only [equation,List.sum_cons,List.sum_append,List.sum_nil,units_sum]
  omega

/-- Unconditional no-vanishing-subsum theorem for every positive legal path,
at every run count. It also covers the all-A case. -/
theorem equation_indecomposable {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) (hw : 0 < w) (hv : Valid r) :
    Indecomposable (equation a r w u) := by
  apply indecomposable_of_tail (equation_sum h)
  apply units_noZero hv a
  · have hu : 0 < u := hw.trans_le (path_le h)
    positivity
  · exact dvd_mul_right _ _

end CollatzConjecture.HV18RunCarry
