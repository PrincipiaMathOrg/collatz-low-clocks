import Collatz.Community.Ledger.OneFamilyTowerSupport
import Collatz.Community.Ledger.OneFamilySparseNeverDrops
import Collatz.Community.Ledger.TowerSecondWindowPhase
import Collatz.Ledger.ShortcutForkFirstContact

/-!
# Exact membership of the paper sparse set on joint congruence representatives

Write `243k+17=2^(r+2)w` and assume `2^K` divides `3^(r+4)w-1`.
At primary depth `r+2 ≥ 60`, the full 18,822-request bit-length test
at every `0 < w ≤ 256·2^K` is exactly `periodTest r w K`. This includes
the first period `243·2^K` of the two coprime congruences.
The test computes a minimum and an endpoint arithmetically and then takes
at most eight ordinary shortcut steps. The proof also gives an input-dependent
sufficient condition beyond those representatives. Both conclusions determine
membership in the project's original set; the sparse comparison remains open
outside separately established funding mechanisms.
-/

namespace CollatzConjecture.SparseTowerWindowMembership

open Function TriplingProfile214ThickOriginalS TriplingOneFamilySparseRequests

private theorem live_iff {x : ℕ} (hx : 0 < x) :
    drops x (Nat.size x) x = false ↔ PaperE x := by
  constructor
  · intro miss j hj
    by_contra! below
    have p : 0 < shortcutStep^[j] x := by
      by_contra! zero
      have lower := worst_halvings x j
      rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at lower
      omega
    have hit := (OneFamilySparseNeverDrops.drops_iff ..).mpr ⟨j,hj,p,below⟩
    rw [hit] at miss
    contradiction
  · intro live
    cases eq : drops x (Nat.size x) x with
    | false => rfl
    | true =>
      obtain ⟨j,hj,_,hj'⟩ := (OneFamilySparseNeverDrops.drops_iff ..).mp eq
      exact False.elim (hj'.not_ge (live j hj))

private theorem short_survival {r w : ℕ} (hr : 58 ≤ r) (hw : 0 < w)
    (short : Nat.size (2^r*w-1) - r ≤ 30) : PaperE (2^r*w-1) := by
  have reserve : 2^31 * 2^r ≤ 3^r := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add 2, pow_add 3, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) a)
  let s := 2^r*w-1
  let z := 3^r*w-1
  have zp : 0 < 3^r*w := by positivity
  have slack : 3^r*w ≤ 2*z := by
    have big : 2 ≤ 3^r*w := (show 2 ≤ 3^r from
      (by decide : 2 ≤ 3^1).trans (Nat.pow_le_pow_right (by decide) (by omega))).trans
      (Nat.le_mul_of_pos_right _ hw)
    dsimp [z]; omega
  intro i hi
  by_cases head : i ≤ r
  · exact odd_run_survives r w hw i head
  let j := i-r
  have seg : i=j+r := by dsimp [j]; omega
  have cap : j ≤ 30 := by dsimp [j]; omega
  rw [seg, iterate_add_apply, odd_run_endpoint r w hw]
  change s ≤ shortcutStep^[j] z
  have h : 2*(2^j*s) ≤ 2^31*(2^r*w) := by
    have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) cap)
      (show s ≤ 2^r*w from Nat.sub_le ..)
    nlinarith only [h2]
  have p : 2^31*(2^r*w) ≤ 3^r*w := by simpa only [mul_assoc] using Nat.mul_le_mul_right w reserve
  have stay : 2^j*s ≤ z := by omega
  exact Nat.le_of_mul_le_mul_left (stay.trans (worst_halvings z j)) (by positivity)

private theorem arm_exit {r k w n q : ℕ} (hw : 0 < w) (hn : 2 ≤ n)
    (row : 243*k+17=2^(r+2)*w) (phase : 3^(r+4)*w=1+2^n*q) :
    shortcutStep^[n+(r+8)] (576*k+39) = q ∧
    shortcutStep^[n+(r+3)] (486*k+33) = q := by
  have ee : 2^(r+3)*w = 2*(2^(r+2)*w) := by ring
  have hh : 1458*k+102 = 3*2^(r+3)*w := by
    rw [mul_assoc, ee, ← row]; ring
  have event := source_crest (r+3) k w hw hh
  have ex : r+3+5 = r+8 := by omega
  have ey : r+3+1 = r+4 := by omega
  rw [ex,ey,phase] at event
  constructor
  · rw [iterate_add_apply, event, show 1+2^n*q-1=2^n*q by omega, shortcutFork_halvings]
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hn
    have sx : 486*k+33=2^(r+3)*w-1 := by rw [ee, ← row]; omega
    let A := 3^(r+3)*w-1
    have p : 0 < 3^(r+3)*w := by positivity
    have eqA : 3*A+2=4*(2^v*q) := by
      have e : 3^(r+4)*w=3*(3^(r+3)*w) := by ring
      have b : 2^n*q=4*(2^v*q) := by rw [hv,pow_add 2 2 v]; ring
      dsimp [A]; omega
    have aform : A=2*(2*(A/4)+1) := by omega
    have second : shortcutStep^[2] A=2^v*q := by
      change T (T A)=_
      rw [aform, even_step, odd_step]
      omega
    have clock : n+(r+3)=v+(2+(r+3)) := by omega
    rw [clock, iterate_add_apply (f:=shortcutStep) v, iterate_add_apply (f:=shortcutStep) 2,
      sx, odd_run_endpoint (r+3) w hw, second, shortcutFork_halvings]

set_option maxHeartbeats 2000000 in
private theorem three_physical {r k w : ℕ} (hr : 21 ≤ r) (hw : 0 < w)
    (row : 243*k+17=2^(r+2)*w) :
    TriplingMersenneSupport.S (10+144*k) ↔
      PaperE (576*k+39) ∨ PaperE (486*k+33) ∨ PaperE (2^r*w-1) := by
  let s := 2^r*w-1
  have f : 2^(r+2)*w = 4*(2^r*w) := by ring
  have sp : 0 < s := by
    have p := (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ r by omega)).trans
      (Nat.le_mul_of_pos_right (2^r) hw)
    dsimp [s]; omega
  have sz : (243*k+13)/4 = s := by dsimp [s]; omega
  have deep : 2^23 ∣ 243*k+17 := by
    rw [row]; exact (pow_dvd_pow 2 (by omega : 23≤r+2)).trans (dvd_mul_right ..)
  refine (OneFamilyTowerSupport.sparse_iff_three_sources k deep).trans ?_
  apply or_congr (live_iff (by omega : 0<576*k+39))
  apply or_congr (live_iff (by omega : 0<486*k+33))
  change drops ((243*k+13)/4) (Nat.size ((243*k+13)/4)) ((243*k+13)/4)=false ↔ PaperE s
  exact (show (drops ((243*k+13)/4) _ _=false) ↔ (drops s (Nat.size s) s=false) by rw [sz]).trans (live_iff sp)

/-- Beyond the third source's initial `r` odd steps, `n` protected secondary steps suffice
whenever their explicit gain covers every remaining step in its binary-length horizon. -/
theorem sparse_iff_third_of_gain {r k w n q : ℕ} (hr : 21 ≤ r) (hw : 0 < w)
    (row : 243*k+17=2^(r+2)*w) (phase : 3^(r+4)*w=1+2^n*q) (hn : 15 ≤ n)
    (room : n+8 ≤ Nat.size (2^r*w-1)-r)
    (gain : 2^(Nat.size (2^r*w-1)-r-n) ≤ 3^((n-11)/2)) :
    TriplingMersenneSupport.S (10+144*k) ↔ PaperE (2^r*w-1) := by
  let s := 2^r*w-1
  let z := 3^r*w-1
  have f : 2^(r+2)*w = 4*(2^r*w) := by ring
  have a0 : s ≤ 576*k+39 := by dsimp [s]; omega
  have a1 : s ≤ 486*k+33 := by dsimp [s]; omega
  have transfer (sq : s ≤ q) : PaperE s := by
    have zval : 81*(z+1)=1+2^n*q := by
      have p : 0<3^r*w := by positivity
      have e : 3^(r+4)*w=81*(3^r*w) := by ring
      dsimp [z]; omega
    have pre := TowerSecondWindowEndpoint.post_window_lower hn zval
    intro i iwin
    by_cases early : i≤r
    · exact odd_run_survives r w hw i early
    let j := i-r
    have cut : i=j+r := by dsimp [j]; omega
    rw [cut,iterate_add_apply,odd_run_endpoint r w hw]
    change s ≤ shortcutStep^[j] z
    by_cases first : j≤n
    · exact sq.trans ((Nat.le_mul_of_pos_left q (by positivity : 0<3^((n-11)/2))).trans (pre j first))
    let v := j-n
    have small : v ≤ Nat.size s-r-n := by dsimp [v,j]; change i≤Nat.size s at iwin; omega
    have room2 := (Nat.pow_le_pow_right (by decide : 0<2) small).trans gain
    have low := (Nat.mul_le_mul room2 sq).trans (pre n (le_refl n))
    have enough := low.trans (worst_halvings (shortcutStep^[n] z) v)
    rw [show j=v+n by dsimp [v]; omega, iterate_add_apply]
    exact Nat.le_of_mul_le_mul_left enough (by positivity)
  refine (three_physical hr hw row).trans ?_
  constructor
  · rintro (left | mid | done)
    · have ex := (arm_exit hw (by omega : 2≤n) row phase).1
      have cl : n+(r+8) ≤ Nat.size (576*k+39) := by
        have h := Nat.size_le_size a0
        change n+8 ≤ Nat.size s-r at room
        omega
      have sub := left _ cl
      rw [ex] at sub
      exact transfer (a0.trans sub)
    · have ex := (arm_exit hw (by omega : 2≤n) row phase).2
      have cl : n+(r+3) ≤ Nat.size (486*k+33) := by
        have h := Nat.size_le_size a1
        change n+8 ≤ Nat.size s-r at room
        omega
      have sub := mid _ cl
      rw [ex] at sub
      exact transfer (a1.trans sub)
    · exact done
  · exact Or.inr ∘ Or.inr

/-- All first-period representatives of the two congruences have a single surviving-source
test for sparse membership. This holds at every secondary depth and primary depth `r+2 ≥ 60`,
including cases where the secondary sum misses the original rank price. -/
theorem sparse_iff_third_first_period {r k w K : ℕ} (hr : 58 ≤ r) (hw : 0 < w)
    (row : 243*k+17=2^(r+2)*w) (period : w ≤ 256*2^K)
    (phase : 2^K ∣ 3^(r+4)*w-1) :
    TriplingMersenneSupport.S (10+144*k) ↔ PaperE (2^r*w-1) := by
  let s := 2^r*w-1
  let h := Nat.size s-r
  by_cases early : h ≤ 30
  · have hit := short_survival hr hw early
    exact ⟨fun _ => hit, fun _ => (three_physical (by omega) hw row).mpr (Or.inr (Or.inr hit))⟩
  let n := h-8
  have hbound : h ≤ K+8 := by
    have size : Nat.size s ≤ r+(K+8) := by
      apply Nat.size_le.mpr
      calc
        s < 2^r*w := Nat.sub_lt (by positivity) (by decide)
        _ ≤ 2^r*(256*2^K) := Nat.mul_le_mul_left _ period
        _ = (2:ℕ)^(r+(K+8)) := by rw [pow_add 2 r, pow_add 2 K]; ring
    dsimp [h]; omega
  have dvd : 2^n ∣ 3^(r+4)*w-1 := (pow_dvd_pow 2 (by dsimp [n]; omega : n≤K)).trans phase
  obtain ⟨q,hq⟩ := dvd
  have pos : 0 < 3^(r+4)*w := by positivity
  have ph : 3^(r+4)*w=1+2^n*q := by omega
  apply sparse_iff_third_of_gain (by omega) hw row ph (by dsimp [n]; omega)
  · change n+8≤h; dsimp [n]; omega
  · change 2^(h-n) ≤ 3^((n-11)/2)
    have hn : h-n=8 := by dsimp [n]; omega
    rw [hn]
    exact (by decide : 2^8 ≤ 3^6).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega))

/-- Inclusive test of successive states over the final suffix. -/
private def tailAbove (s : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (s ≤ x)
  | j+1, x => decide (s ≤ x) && tailAbove s j (shortcutStep x)

private theorem tailAbove_iff (s j x : ℕ) :
    tailAbove s j x=true ↔ ∀ v≤j, s ≤ shortcutStep^[v] x := by
  induction j generalizing x with
  | zero => simp [tailAbove]
  | succ j ih =>
    rw [tailAbove, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨at_zero, later⟩ v hv
      cases v with
      | zero => exact at_zero
      | succ v => exact later v (by omega)
    · intro bound
      exact ⟨bound 0 (by omega), fun v hv => bound (v+1) (by omega)⟩

/-- The protected prefix contributes its explicit minimum; only the short suffix is iterated. -/
def periodTest (r w K : ℕ) : Bool :=
  let h := Nat.size (w-1)
  let n := min h K
  let s := 2^r*w-1
  let z := 3^r*w-1
  let q := (3^(r+4)*w-1)/2^n
  decide (s ≤ TowerSecondWindowEndpoint.windowMinimum n z q) &&
    tailAbove s (h-n) (TowerSecondWindowEndpoint.windowEnd n z q)

private theorem period_test_iff {r w K : ℕ} (hw : 0<w) (phase : 2^K ∣ 3^(r+4)*w-1) :
    PaperE (2^r*w-1) ↔ periodTest r w K = true := by
  let h := Nat.size (w-1)
  let n := min h K
  let s := 2^r*w-1
  let z := 3^r*w-1
  let Y := 3^(r+4)*w-1
  let q := Y/2^n
  have nh : n ≤ h := min_le_left ..
  have div : 2^n ∣ Y := (pow_dvd_pow 2 (show n≤K from min_le_right ..)).trans phase
  have form : 2^n*q = Y := Nat.mul_div_cancel' div
  have hz : 81*(z+1)=1+2^n*q := by
    have zpos : 0<3^r*w := by positivity
    have Ypos : 0<3^(r+4)*w := by positivity
    have he : 3^(r+4)*w=81*(3^r*w) := by ring
    rw [form]; dsimp [z,Y]; omega
  have sm : Nat.size s=r+h := TowerSecondWindowEndpoint.source_size r w hw
  have reduction : PaperE s ↔ ∀ j≤h, s ≤ shortcutStep^[j] z := by
    constructor
    · intro live j hj
      have ht := live (j+r) (by omega)
      simpa only [iterate_add_apply, s, z, odd_run_endpoint r w hw] using ht
    · intro tail i hi
      by_cases ini : i≤r
      · exact odd_run_survives r w hw i ini
      let j:=i-r
      have split : i=j+r := by dsimp [j]; omega
      have cap : j ≤ h := by change i≤Nat.size s at hi; dsimp [j]; omega
      rw [split,iterate_add_apply, odd_run_endpoint r w hw]
      exact tail j cap
  obtain ⟨⟨a,ha,at_min⟩, lower⟩ := TowerSecondWindowEndpoint.minimum_spec hz
  have terminal := TowerSecondWindowEndpoint.end_spec hz
  change PaperE s ↔
    (decide (s ≤ TowerSecondWindowEndpoint.windowMinimum n z q) &&
     tailAbove s (h-n) (TowerSecondWindowEndpoint.windowEnd n z q)) = true
  rw [reduction]
  simp only [Bool.and_eq_true,tailAbove_iff,decide_eq_true_eq]
  constructor
  · intro tail
    refine ⟨at_min ▸ tail a (ha.trans nh), ?_⟩
    intro v hv
    have hx := tail (v+n) (by omega)
    rwa [iterate_add_apply,terminal] at hx
  · rintro ⟨beginning,tail⟩ j hj
    by_cases start : j≤n
    · exact beginning.trans (lower j start)
    · let v:=j-n
      have split : j=v+n := by dsimp [v]; omega
      rw [split,iterate_add_apply,terminal]
      exact tail v (by dsimp [v]; omega)

/-- Exact decision on every first CRT period at every primary depth at least 60.
There are at most eight ordinary shortcuts after evaluating the two arithmetic formulas. -/
theorem sparse_first_period_decision {r k w K : ℕ} (hr : 58 ≤ r) (hw : 0<w)
    (row : 243*k+17=2^(r+2)*w) (period : w ≤ 256*2^K) (phase : 2^K ∣ 3^(r+4)*w-1) :
    (TriplingMersenneSupport.S (10+144*k) ↔ periodTest r w K = true) ∧
      Nat.size (w-1) - min (Nat.size (w-1)) K ≤ 8 := by
  refine ⟨(sparse_iff_third_first_period hr hw row period phase).trans (period_test_iff hw phase), ?_⟩
  have size : Nat.size (w-1) ≤ K+8 := by
    apply Nat.size_le.mpr
    rw [pow_add]; norm_num; omega
  omega

open TowerSecondWindowPhase in
/-- For each fixed height, the explicit thresholds force membership or exclusion for every
physical cofactor in the band. The interval between thresholds spans at most 40 exponents
by `TowerSecondWindowPhase.transition_width`. -/
theorem sparse_band_phase {r K w q k : ℕ} (hr : 58 ≤ r) (hK : 15 ≤ K)
    (lo : 2^K ≤ w) (hi : w ≤ 256*2^K) (row : 243*k+17=2^(r+2)*w)
    (phase : 3^(r+4)*w=1+2^K*q) :
    (256*denominator r K ≤ multiplier r K → TriplingMersenneSupport.S (10+144*k)) ∧
    (multiplier r K < denominator r K → ¬TriplingMersenneSupport.S (10+144*k)) := by
  have hw : 0<w := (by positivity : 0<2^K).trans_le lo
  have div : 2^K ∣ 3^(r+4)*w-1 := ⟨q,by omega⟩
  have s := sparse_iff_third_first_period hr hw row hi div
  obtain ⟨live,drop⟩ := band_phase hK lo hi phase
  exact ⟨fun high => s.mpr (live high), fun low hit => drop low (s.mp hit)⟩

open TowerSecondWindowPhase in
private theorem cofinal_high_ray {r : ℕ} (hr : 58 ≤ r) :
    256*denominator r (2*r-3) ≤ multiplier r (2*r-3) := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hr
  unfold multiplier denominator
  rw [show (2*r-3-11)%2=0 by omega,pow_zero,mul_one,
    show r+4+(2*r-3-11)/2=113+2*v by omega,
    show r+(2*r-3)=171+3*v by omega,pow_add (2:ℕ) 171 _,pow_add (3:ℕ) 113 _,
    pow_mul,pow_mul,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) v)

private theorem cofinal_price {r : ℕ} (hr : 75 ≤ r) : 196609*3^(r+4) ≤ 2^(2*r-3) := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hr
  rw [show r+4=79+v by omega, show 2*r-3=147+2*v by omega, pow_add 3 79,
    pow_add 2 147, pow_mul, ←mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) v)

/-- At every primary depth from 77 on, there are genuine parents on both sides of the
sparse transition. The positive side pays the original rank through the indicated
secondary halving window. Both displayed clock lengths grow with the primary depth. -/
theorem paid_and_excluded_at_every_depth {r : ℕ} (hr : 75 ≤ r) :
    (∃ k w q : ℕ, 2^(2*r-3) ≤ w ∧ w < 244*2^(2*r-3) ∧
        243*k+17=2^(r+2)*w ∧ 3^(r+4)*w=1+2^(2*r-3)*q ∧
        TriplingMersenneSupport.S (10+144*k) ∧ 0 < q ∧ 196609*q ≤ 10+144*k) ∧
    (∃ k w q : ℕ, 2^(11+4*r) ≤ w ∧ w < 244*2^(11+4*r) ∧
        243*k+17=2^(r+2)*w ∧ 3^(r+4)*w=1+2^(11+4*r)*q ∧
        ¬TriplingMersenneSupport.S (10+144*k)) := by
  constructor
  · let K:=2*r-3
    have hK : 15≤K := by dsimp [K]; omega
    obtain ⟨k,w,q,lo,hi,qp,row,phase⟩ := TowerSecondWindowPhase.band_crt r K hK
    have selected := (sparse_band_phase (by omega) hK lo (by omega) row phase).1
      (cofinal_high_ray (by omega))
    have c := Nat.mul_le_mul_right w (cofinal_price hr)
    change (196609*3^(r+4))*w ≤ 2^K*w at c
    rw [mul_assoc,phase] at c
    have cost : 196609*q ≤ w := by
      apply Nat.le_of_mul_le_mul_left (c:=2^K) _ (by positivity)
      nlinarith only [c]
    have two := Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤r+2 by omega))
    exact ⟨k,w,q,lo,hi,row,phase,selected,qp,by omega⟩
  · let K:=11+4*r
    have hK : 15≤K := by dsimp [K]; omega
    obtain ⟨k,w,q,lo,hi,_,row,phase⟩ := TowerSecondWindowPhase.band_crt r K hK
    have excluded := (sparse_band_phase (by omega) hK lo (by omega) row phase).2
      (TowerSecondWindowPhase.phase_bracket (by omega)).2
    exact ⟨k,w,q,lo,hi,row,phase,excluded⟩

end CollatzConjecture.SparseTowerWindowMembership
