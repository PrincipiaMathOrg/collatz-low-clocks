import Collatz.Community.Ledger.ReciprocalGainTransfer

/- A comparison of paths after appending the same continuation. Only the
   unmatched clock difference contributes to the loss. All arguments are
   pointwise and valid on repeated segments as well as simple paths. -/
namespace CollatzConjecture.CommonContinuation
open Function ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

def gain (h x : ℕ) : ℝ := (shortcutSlope h x : ℝ)/2^h
def price (h x : ℕ) : ℝ := (shortcutStep^[h] x : ℝ)/gain h x
def rate (n : ℕ) : ℝ := 1 + 1/(3*(n:ℝ))

def Linked (n x : ℕ) : Prop :=
  0 < x ∧ ∃ i j : ℕ, shortcutStep^[i] n = shortcutStep^[j] x

theorem self {n : ℕ} (hn : 0<n) : Linked n n := ⟨hn,0,0,rfl⟩

theorem Linked.join {n x y : ℕ} (hx : Linked n x) (hy : Linked x y) :
    Linked n y := by
  obtain ⟨_,i,j,hij⟩ := hx
  obtain ⟨p,a,b,hab⟩ := hy
  refine ⟨p,a+i,j+b,?_⟩
  rw [iterate_add_apply,iterate_add_apply,hij,←hab,←iterate_add_apply,←iterate_add_apply,
    Nat.add_comm a j]

theorem Linked.future {n x : ℕ} (hx : Linked n x) (k : ℕ) :
    Linked n (shortcutStep^[k] x) :=
  hx.join ⟨positive_iter hx.1 k,k,0,rfl⟩

theorem Linked.floor {n x : ℕ} (hx : Linked n x) (hno : ¬ MeetsSmaller n) :
    n ≤ x := by
  by_contra! h
  obtain ⟨p,i,j,he⟩ := hx
  obtain ⟨a,ha⟩ := exists_collatzIterate_eq_shortcutIterate i n
  obtain ⟨b,hb⟩ := exists_collatzIterate_eq_shortcutIterate j x
  exact hno ⟨x,a,b,p,h,ha.trans (he.trans hb.symm)⟩

theorem gain_pos (h x : ℕ) : 0 < gain h x := by
  have := shortcutSlope_pos h x
  unfold gain
  positivity

theorem gain_formula (h x : ℕ) : gain h x = 3^shortcutOddCount h x / 2^h := by
  unfold gain
  rw [shortcutSlope_eq_three_pow]
  norm_cast

theorem price_add (i r x : ℕ) :
    price (i+r) x * gain i x = price r (shortcutStep^[i] x) := by
  have gh : gain (i+r) x = gain i x * gain r (shortcutStep^[i] x) := by
    unfold gain
    rw [shortcutSlope_add,Nat.cast_mul,pow_add]
    ring
  unfold price
  rw [gh,show shortcutStep^[i+r] x = shortcutStep^[r] (shortcutStep^[i] x)
    by rw [← iterate_add_apply,add_comm]]
  have hp := gain_pos i x
  have hq := gain_pos r (shortcutStep^[i] x)
  field_simp

theorem start_le (h x : ℕ) : (x:ℝ) ≤ price h x := by
  rw [price,le_div_iff₀ (gain_pos h x),gain,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_comm (x:ℝ),mul_comm (shortcutStep^[h] x : ℝ)]
  exact_mod_cast shortcutSlope_mul_le_shortcutIterate h x

theorem price_mul (i x : ℕ) : price i x * gain i x = (shortcutStep^[i] x:ℝ) := by
  rw [price,div_mul_cancel₀ _ (gain_pos i x).ne']

theorem mono {i j : ℕ} (x : ℕ) (h : i≤j) : price i x ≤ price j x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  apply le_of_mul_le_mul_right _ (gain_pos i x)
  rw [price_add,price_mul]
  exact start_le _ _

theorem rate_ge (n : ℕ) : 1 ≤ rate n := by unfold rate; simp

private theorem one_step {x n : ℕ} (hn : 0<n) (hx : n≤x) :
    (shortcutStep x:ℝ) ≤ gain 1 x * x * rate n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx' : (n:ℝ)≤x := by exact_mod_cast hx
  by_cases he : Even x
  · have eq : 2 * (shortcutStep x:ℝ)=x := by
      exact_mod_cast (show 2*shortcutStep x=x by
        rw [shortcutStep,ite_eq_left he]; rw [Nat.even_iff] at he; omega)
    have hg : gain 1 x = 1/2 := by simp [gain,shortcutSlope,he]
    rw [hg]
    exact le_trans (by linarith : (shortcutStep x:ℝ) ≤ 1/2*(x:ℝ))
      (le_mul_of_one_le_right (by positivity) (rate_ge n))
  · have eq : 2 * (shortcutStep x:ℝ)=3*x+1 := by
      exact_mod_cast (show 2*shortcutStep x=3*x+1 by
        rw [shortcutStep,ite_eq_right he]; rw [Nat.even_iff] at he; omega)
    have hg : gain 1 x = 3/2 := by norm_num [gain,shortcutSlope,he]
    rw [hg,rate]
    field_simp
    nlinarith

theorem relative {n x : ℕ} (hn : 0<n) (hx : Linked n x)
    (hno : ¬ MeetsSmaller n) (k : ℕ) :
    price k x ≤ x * rate n ^ k := by
  induction k generalizing x with
  | zero => simp [price,gain,shortcutSlope]
  | succ k ih =>
    rw [show k+1=1+k by omega]
    apply le_of_mul_le_mul_right _ (gain_pos 1 x)
    rw [price_add]
    apply le_trans (ih (hx.future 1))
    rw [iterate_one]
    have hq : 0 < rate n := lt_of_lt_of_le (by norm_num) (rate_ge n)
    apply le_trans (mul_le_mul_of_nonneg_right (one_step hn (hx.floor hno))
      (by positivity : 0 ≤ rate n ^ k))
    rw [pow_add,pow_one]
    exact le_of_eq (by ring)

/-- For any two paths arriving together the odd/even decisions agree after arrival.
    The lagging path pays for only the missing steps at horizon H. -/
theorem comparison {n m y h j H : ℕ} (hn : 0<n) (hno : ¬ MeetsSmaller n)
    (hm : Linked n m) (hh : h ≤ H)
    (he : shortcutStep^[h] y = shortcutStep^[j] m) :
    price H m * gain j m ≤ price H y * (gain h y * rate n ^ (h-j)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hh
  have ha : price (j+s) m * gain j m = price (h+s) y * gain h y := by
    rw [price_add,price_add,he]
  have hb : price (h+s) m ≤ price (j+s) m * rate n^(h-j) := by
    apply (mono m (by omega : h+s ≤ j+s+(h-j))).trans
    apply le_of_mul_le_mul_right _ (gain_pos (j+s) m)
    rw [price_add,mul_right_comm (price (j+s) m),price_mul]
    exact relative hn (hm.future (j+s)) hno _
  apply le_trans (mul_le_mul_of_nonneg_right hb (gain_pos j m).le)
  rw [mul_right_comm (price (j+s) m),ha,mul_assoc]

/-- A winning start survives every prefix in this window, including every
    competing arrival with a longer clock. Equal scores favor smaller starts. -/
def Survives (n H y : ℕ) : Prop :=
  ∀ h ≤ H, ∀ m j : ℕ, 0 < m → shortcutStep^[h] y = shortcutStep^[j] m →
    gain j m ≤ gain h y * rate n ^ (h-j) ∧
    (gain h y * rate n ^ (h-j) ≤ gain j m → y ≤ m)

theorem minimizer {n : ℕ} (hn : 0<n) (H : ℕ) :
    ∃ y, Linked n y ∧ ∀ m, Linked n m →
      price H y ≤ price H m ∧ (price H m ≤ price H y → y ≤ m) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (price H n)
  let F := (Finset.range N).filter (Linked n)
  have he : n ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    exact_mod_cast (start_le H n).trans_lt hN),self hn⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image F (price H) ⟨n,he⟩
  have hvn := hmin n he
  have hbest : ∀ m, Linked n m → price H v ≤ price H m := by
    intro m hm
    by_cases hmN : m < N
    · exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN,hm⟩)
    · have hge : (N:ℝ) ≤ m := by exact_mod_cast (Nat.le_of_not_gt hmN)
      exact hvn.trans (hN.le.trans (hge.trans (start_le H m)))
  have ex : ∃ z, Linked n z ∧ price H z ≤ price H v :=
    ⟨v,(Finset.mem_filter.mp hv).2,le_rfl⟩
  obtain ⟨hs,hp⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hs,?_⟩
  intro m hm
  exact ⟨hp.trans (hbest m hm), fun h => Nat.find_min' ex ⟨hm,h.trans hp⟩⟩

theorem protected_source {n : ℕ} (hn : 0<n) (hno : ¬ MeetsSmaller n) (H : ℕ) :
    ∃ y, Linked n y ∧ n ≤ y ∧ (y:ℝ) ≤ price H n ∧ Survives n H y := by
  obtain ⟨y,hy,hmin⟩ := minimizer hn H
  have py : 0 < price H y :=
    lt_of_lt_of_le (by exact_mod_cast hy.1 : (0:ℝ)<y) (start_le H y)
  refine ⟨y,hy,hy.floor hno,(start_le H y).trans (hmin _ (self hn)).1,?_⟩
  intro h hh m j hm he
  have hm' : Linked n m := hy.join ⟨hm,h,j,he⟩
  have hcomp := comparison hn hno hm' hh he
  obtain ⟨ht,hlex⟩ := hmin _ hm'
  constructor
  · apply le_of_mul_le_mul_left _ py
    exact (mul_le_mul_of_nonneg_right ht (gain_pos j m).le).trans hcomp
  · intro hwin
    apply hlex
    apply le_of_mul_le_mul_right _ (gain_pos j m)
    exact hcomp.trans (mul_le_mul_of_nonneg_left hwin py.le)

theorem prove_by_replacements {n H : ℕ} (hn : 0<n)
    (hit : ∀ y : ℕ, n ≤ y → (y:ℝ) ≤ price H n → ¬Survives n H y) :
    MeetsSmaller n := by
  by_contra hno
  obtain ⟨y,_,hl,hu,hs⟩ := protected_source hn hno H
  exact hit y hl hu hs

#print axioms comparison
#print axioms protected_source
#print axioms prove_by_replacements
end
end CollatzConjecture.CommonContinuation
