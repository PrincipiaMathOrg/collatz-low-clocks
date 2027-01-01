import Collatz.Community.Ledger.ShiftedForkComparison
import Collatz.Community.Ledger.ShortLagAdvantage

/-!
Sharp comparison on the original start, including longer competing paths.
The other side of C9's Farey separation follows from the same adjacent
fractions. The affine shift permits both of C4's companions to be used.
-/
namespace CollatzConjecture.ExactForkGain
open Function CommonContinuation ShortLagAdvantage InverseForkAtPhase
open Q5InversePrefix ShiftedForkComparison
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1200
set_option maxRecDepth 8000
noncomputable section

/-- The reverse gap, for a competitor with more steps. -/
theorem reverse_gap {d e : ℕ} (hd : d ≤ 1538) (hr : (2:ℝ)^d < 3^e) :
    25001*(2:ℝ)^d ≤ 25000*3^e := by
  have hi : (3:ℝ)^306 ≤ 2^485 := by norm_num
  have lo : 25001*(2:ℝ)^1054 ≤ 25000*3^665 := by norm_num
  have hor : d*306 < 485*e := by
    have ha : (2:ℝ)^(d*306) < (3:ℝ)^(e*306) := by
      rw [pow_mul,pow_mul]
      exact pow_lt_pow_left₀ (n:=306) hr (by positivity) (by norm_num)
    have hb : (3:ℝ)^(e*306) ≤ (2:ℝ)^(485*e) := by
      rw [Nat.mul_comm e,pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hi e
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (ha.trans_le hb)
  let u := 485*e-d*306
  let v := 1054*e-d*665
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hv : d*665 ≤ 1054*e := by omega
  have h1 : 1054*u=d+485*v := by dsimp [u,v]; omega
  have h2 : 665*u=e+306*v := by dsimp [u,v]; omega
  have hrat : (25001:ℝ)/25000 ≤ 3^665/2^1054 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ 25000]
    exact lo
  have hm : (25001:ℝ)/25000 ≤ (3^665/2^1054)^u :=
    hrat.trans (le_self_pow₀ ((by norm_num : (1:ℝ)≤25001/25000).trans hrat) (by omega))
  rw [div_pow,←pow_mul,←pow_mul,h1,h2,pow_add,pow_add,
    div_le_div_iff₀ (by norm_num) (by positivity)] at hm
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^(485*v))
  rw [mul_assoc]
  apply hm.trans
  rw [mul_comm _ (25000:ℝ),mul_assoc]
  gcongr
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hi v

theorem forward {d k a : ℕ} (hd : d ≤ 1538) (hr : (3:ℝ)^k < 2^d*3^a) :
    25001*(3:ℝ)^k ≤ 25000*(2^d*3^a) := by
  rcases le_total a k with h|h
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_comm] at hr
    have hu := lt_of_mul_lt_mul_right hr (by positivity : (0:ℝ)≤3^a)
    have hv := mul_le_mul_of_nonneg_right (separation hd hu) (by positivity : (0:ℝ)≤3^a)
    rw [pow_add]
    linarith only [hv,show (0:ℝ)<3^a*3^e by positivity]
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add] at hr ⊢
    by_cases he : e=0
    · subst e
      have hdp : d≠0 := by intro he; simp [he] at hr
      have ht : (2:ℝ) ≤ 2^d := le_self_pow₀ (by norm_num) hdp
      have hv := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ)≤3^k)
      rw [pow_zero,mul_one]
      linarith only [hv,show (0:ℝ)<3^k by positivity]
    · have ht : (3:ℝ) ≤ 3^e := le_self_pow₀ (by norm_num) he
      have hu := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=d)
      have hw : (3:ℝ)^k*3 ≤ 2^d*(3^k*3^e) := by
        calc
          _ ≤ 1*(3^k*3^e) := by rw [one_mul]; gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
      linarith only [hw,show (0:ℝ)<3^k by positivity]

theorem backward {d k a : ℕ} (hd : d ≤ 1538) (hr : (2:ℝ)^d*3^k < 3^a) :
    25001*((2:ℝ)^d*3^k) ≤ 25000*3^a := by
  have hk : k ≤ a := by
    by_contra! hh
    have hw := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hh.le
    have hu := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=d)
    exact (not_le_of_gt hr) (hw.trans (le_mul_of_one_le_left (by positivity) hu))
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,mul_comm ((3:ℝ)^k)] at hr
  have hu := lt_of_mul_lt_mul_right hr (by positivity : (0:ℝ)≤3^k)
  have hv := mul_le_mul_of_nonneg_right (reverse_gap hd hu) (by positivity : (0:ℝ)≤3^k)
  rw [pow_add]
  linarith only [hv]

/-- The source and competing clocks can be arbitrarily large. -/
theorem gap {i j k a : ℕ} (hij : i ≤ j+1538) (hji : j ≤ i+1538)
    (hp : (2:ℕ)^i*3^k < 2^j*3^a) :
    25001*((2:ℕ)^i*3^k) ≤ 25000*(2^j*3^a) := by
  have hr : (2:ℝ)^i*3^k < 2^j*3^a := by exact_mod_cast hp
  suffices hh : 25001*((2:ℝ)^i*3^k) ≤ 25000*(2^j*3^a) by exact_mod_cast hh
  rcases le_total i j with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc] at hr
    have hu := lt_of_mul_lt_mul_left hr (by positivity : (0:ℝ)≤2^i)
    have hv := mul_le_mul_of_nonneg_left (forward (by omega : d≤1538) hu)
      (by positivity : (0:ℝ)≤2^i)
    rw [pow_add]
    linarith only [hv]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc] at hr
    have hu := lt_of_mul_lt_mul_left hr (by positivity : (0:ℝ)≤2^j)
    have hv := mul_le_mul_of_nonneg_left (backward (by omega : d≤1538) hu)
      (by positivity : (0:ℝ)≤2^j)
    rw [pow_add]
    linarith only [hv]

theorem shifted_short {n h : ℕ} (hn : 12500*h < n) (hno : ¬MeetsSmaller n) :
    25000*2^h*(shortcutStep^[h] n+1) < 25001*3^shortcutOddCount h n*(n+1) := by
  have hp : 0 < n := by omega
  have hx := ((self hp).future h).floor hno
  have hq : (12500:ℝ)*h < n := by exact_mod_cast hn
  have ht : CommonContinuation.rate n ^ h < 25001/25000 := by
    apply lt_of_le_of_lt (linear_rate hp (show h≤n by omega))
    field_simp
    linarith only [hq]
  have hr := (relative hp (self hp) hno h).trans_lt
    (mul_lt_mul_of_pos_left ht (by positivity : (0:ℝ)<n))
  rw [price,div_lt_iff₀ (gain_pos _ _),gain_formula,←mul_div_assoc,
    lt_div_iff₀ (by positivity)] at hr
  have hd : 25000*2^h*shortcutStep^[h] n < 25001*3^shortcutOddCount h n*n := by
    have he : (25000:ℝ)*2^h*(shortcutStep^[h] n:ℝ) < 25001*3^shortcutOddCount h n*n := by
      linarith only [hr]
    exact_mod_cast he
  have hs : (25000:ℕ)*2^h < 25001*3^shortcutOddCount h n :=
    Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ hx).trans_lt hd)
  rw [mul_add,mul_one,mul_add (25001*_) n,mul_one]
  exact Nat.add_lt_add hd hs

theorem exists_power (w : List Bool) : ∃ a : ℕ, mul3 w = 3^a := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    obtain ⟨a,ha⟩ := ih
    cases b
    · exact ⟨a,ha⟩
    · exact ⟨a+1,by rw [mul3,ha,pow_succ']⟩

/-- Strict comparison is enough. The shifted size ratio is 3^p / 2^q.
Time j of the inverse path can exceed h+q by as many as 1538 steps. -/
theorem exact_word {n h y p q : ℕ} (w : List Bool) (hn : 12500*h < n)
    (hy : Linked n y) (hr : 2^q*(y+1) ≤ 3^p*(shortcutStep^[h] n+1)) (hw : Fits w y)
    (hl : w.length ≤ h+q+1538) (hu : h+q ≤ w.length+1538)
    (hg : 3^p*2^w.length*3^shortcutOddCount h n < 2^q*2^h*mul3 w) :
    MeetsSmaller n := by
  by_contra hno
  obtain ⟨a,ha⟩ := exists_power w
  have hh : 2^w.length*3^(p+shortcutOddCount h n) < 2^(h+q)*3^a := by
    rw [pow_add,pow_add,←ha]
    linarith only [hg]
  have hs := gap hl hu hh
  rw [pow_add,pow_add,←ha] at hs
  obtain ⟨m,hm,ht,he⟩ := realize w y hy.1 hw
  have hnm := (hy.join (show Linked y m from ⟨hm,0,w.length,ht.symm⟩)).floor hno
  have hshift : mul3 w*(m+1) ≤ 2^w.length*(y+1) := by
    rw [mul_add,mul_one,mul_add (2^w.length),mul_one,←he]
    have := offset_bound w
    omega
  have hm' := (Nat.mul_le_mul_left (mul3 w) (Nat.succ_le_succ hnm)).trans hshift
  have hc : 25000*2^q*2^h*mul3 w*(n+1) < 25000*2^q*2^h*mul3 w*(n+1) := by
    calc
      _ = (25000*2^q*2^h)*(mul3 w*(n+1)) := by ring
      _ ≤ (25000*2^q*2^h)*(2^w.length*(y+1)) := Nat.mul_le_mul_left _ hm'
      _ = (25000*2^h*2^w.length)*(2^q*(y+1)) := by ring
      _ ≤ (25000*2^h*2^w.length)*(3^p*(shortcutStep^[h] n+1)) := Nat.mul_le_mul_left _ hr
      _ = (3^p*2^w.length)*(25000*2^h*(shortcutStep^[h] n+1)) := by ring
      _ < (3^p*2^w.length)*(25001*3^shortcutOddCount h n*(n+1)) :=
        Nat.mul_lt_mul_of_pos_left (shifted_short hn hno) (by positivity)
      _ = (25001*(2^w.length*(3^p*3^shortcutOddCount h n)))*(n+1) := by ring
      _ ≤ (25000*(2^h*2^q*mul3 w))*(n+1) := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  exact (lt_irrefl _ hc)

/-- For a direct arrival, with a possibly longer inverse word. -/
theorem direct {n h : ℕ} (w : List Bool) (hn : 12500*h < n)
    (hw : Fits w (shortcutStep^[h] n)) (hl : w.length ≤ h+1538) (hu : h ≤ w.length+1538)
    (hg : 2^w.length*3^shortcutOddCount h n < 2^h*mul3 w) :
    MeetsSmaller n := by
  apply exact_word (p:=0) (q:=0) w hn ((self (by omega : 0<n)).future h)
    (by simp) hw (by omega) (by omega)
  simpa only [pow_zero,one_mul] using hg

/-- Both competing clocks may be longer than the source clock.
The original source only needs a strict gain loss in each comparison. -/
theorem two_exits {n h x v : ℕ} (u w : List Bool)
    (hn : 12500*h < n) (h1 : 1<n)
    (hx : shortcutStep^[h] n = x) (hv : x=2*v+1)
    (hu : Fits u v) (hw : Fits w (3*x+2))
    (hu1 : u.length ≤ h+1+1538) (hu2 : h+1 ≤ u.length+1538)
    (hw1 : w.length ≤ h+1538) (hw2 : h ≤ w.length+1538)
    (hp : 2^u.length*3^shortcutOddCount h n < 2*2^h*mul3 u)
    (hq : 3*2^w.length*3^shortcutOddCount h n < 2^h*mul3 w) :
    MeetsSmaller n := by
  have hl : Linked n x := hx ▸ (self (show 0<n by omega)).future h
  by_cases hf : v=0
  · by_contra hno
    have := hl.floor hno
    omega
  rcases alternative x v hv with ⟨i,hi'⟩|⟨b,hb⟩
  · have hlv : Linked n v := hl.join ⟨by omega,i+1,i,hi'.symm⟩
    apply exact_word (p:=0) (q:=1) u hn hlv _ hu hu1 hu2
    · simpa only [pow_zero,pow_one,one_mul] using hp
    · rw [hx,pow_one,pow_zero]; omega
  · have hly : Linked n (3*x+2) := hl.join ⟨by omega,b+2,b+2,(fork_run x b hb).symm⟩
    apply exact_word (p:=1) (q:=0) w hn hly _ hw (by omega) (by omega)
    · simpa only [pow_zero,pow_one,one_mul] using hq
    · rw [hx,pow_one,pow_zero]; omega

/-- A first visit or a bound on repetitions is unnecessary here.
For a one-odd inverse at an endpoint congruent to 2, any strict gain works. -/
theorem one_odd {n h : ℕ} (hn : 12500*h < n) (hh : h ≤ 1539)
    (hx : shortcutStep^[h] n % 3 = 2)
    (hg : 2*3^shortcutOddCount h n < 3*2^h) : MeetsSmaller n := by
  apply direct [true] hn
  · simp only [Fits,mul3,offset,List.length_cons,List.length_nil,Nat.ModEq]
    omega
  · simp
  · simpa using hh
  · simp only [List.length_cons,List.length_nil,mul3,zero_add,pow_one]
    linarith only [hg]

/-- Every suffix consisting of one odd step followed by any even number
of even steps is excluded below gain 3/2, including repeated paths. -/
theorem tail {n i d : ℕ} (hn : 12500*(i+1+2*d)<n) (hh : i+1+2*d ≤ 1539)
    (ho : ¬Even (shortcutStep^[i] n))
    (he : ∀ j < 2*d, Even (shortcutStep^[i+1+j] n))
    (hg : 2*3^shortcutOddCount (i+1+2*d) n < 3*2^(i+1+2*d)) : MeetsSmaller n := by
  have hx : shortcutStep^[i+1] n % 3 = 2 := by
    rw [iterate_succ_apply',shortcutStep,ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  exact one_odd hn hh (paired_halves hx d he) hg

/-- Under nonmerger every date with gain strictly below two starts a
nonempty odd run with an EO exit, even if the run extends past the window. -/
theorem below_two {n h : ℕ} (hn : 12500*(h+1) < n) (hh : h ≤ 1537)
    (hno : ¬MeetsSmaller n) (hg : 3^shortcutOddCount h n < 2*2^h) :
    let x := shortcutStep^[h] n
    ¬Even x ∧ ∃ b : ℕ, Exit x b := by
  let x := shortcutStep^[h] n
  have hl : Linked n x := (self (show 0<n by omega)).future h
  have ho : ¬Even x := by
    intro he
    apply hno
    apply direct (h:=h+1) [] hn (by simp [Fits,mul3,Nat.ModEq,Nat.mod_one])
      (by simp) (by simp; omega)
    have hv : 3^shortcutOddCount (h+1) n = 3^shortcutOddCount h n := by
      rw [←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow,shortcutSlope_add]
      change shortcutSlope h n * shortcutSlope 1 x = shortcutSlope h n
      simp [shortcutSlope,he]
    rw [hv,pow_succ]
    simp only [List.length_nil,pow_zero,one_mul,mul3,mul_one]
    omega
  refine ⟨ho,?_⟩
  have hx := hl.floor hno
  have he : x=2*(x/2)+1 := by rw [Nat.even_iff] at ho; omega
  rcases alternative x (x/2) he with ⟨i,hit⟩|alt
  · have hv : Linked n (x/2) := hl.join ⟨by omega,i+1,i,hit.symm⟩
    exfalso
    apply hno
    apply exact_word (p:=0) (q:=1) (h:=h) [] (by omega) hv
    · change 2^1*(x/2+1) ≤ 3^0*(x+1)
      omega
    · simp [Fits,mul3,Nat.ModEq,Nat.mod_one]
    · simp
    · simp; omega
    · simpa [mul3] using hg
  · exact alt

theorem residue {n h : ℕ} (hn : 12500*(h+1)<n) (hh : h ≤ 1537) (hp : 0<h)
    (hno : ¬MeetsSmaller n) (hg : 2*3^shortcutOddCount h n < 3*2^h) :
    shortcutStep^[h] n % 6 = 1 := by
  have ho := (below_two hn hh hno (by omega)).1
  rw [Nat.even_iff] at ho
  have hnodd : ¬Even n := fun e => hno (meetsSmaller_of_even (by omega) e)
  have hu : shortcutStep^[h] n % 3 ≠ 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact VisitShellCompression.unit_after_odd hnodd i
  have hx : shortcutStep^[h] n % 3 ≠ 2 :=
    fun hx => hno (one_odd (by omega) (by omega) hx hg)
  omega

#print axioms reverse_gap
#print axioms gap
#print axioms shifted_short
#print axioms exact_word
#print axioms direct
#print axioms two_exits
#print axioms tail
#print axioms below_two
#print axioms residue
end
end CollatzConjecture.ExactForkGain
