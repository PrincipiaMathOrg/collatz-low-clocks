import Collatz.Community.Ledger.ATGLateStay

/-!
# A finite tilted count for the actual shortcut words

The tilt 4:3 costs an exponentially small tail above 22u odd departures
in 40u steps. On the retained starts through Y = 2^(40u), the state by
then is at most 2^(35u+1). We will use the other five u bits for growth
inside a block of one of the positive-density predecessor paths.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Function

def oddCount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => oddCount k x + if Even (shortcutStep^[k] x) then 0 else 1

theorem mult_eq_count (k x : ℕ) : mult k x = 3^oddCount k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mult,ih,oddCount,pow_add,mul_comm]
    simp only [factor]
    split <;> simp

theorem same_count (k x : ℕ) : oddCount k (x+2^k) = oddCount k x := by
  have h := (mult_lift k x 1).1
  rw [mul_one,mult_eq_count,mult_eq_count] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) h

theorem oddCount_le (k x : ℕ) : oddCount k x ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [oddCount]; split <;> omega

def wordCost (k x : ℕ) := 4^oddCount k x * 3^(k-oddCount k x)

theorem wordCost_step (k x : ℕ) : wordCost (k+1) x =
    (if Even (shortcutStep^[k] x) then 3 else 4)*wordCost k x := by
  have h := oddCount_le k x
  unfold wordCost
  rw [oddCount]
  split
  · rw [add_zero,show k+1-oddCount k x = k-oddCount k x+1 by omega,pow_succ]
    ring
  · rw [show k+1-(oddCount k x+1) = k-oddCount k x by omega,pow_succ]
    ring

theorem wordCost_pair (k x : ℕ) :
    wordCost (k+1) x + wordCost (k+1) (x+2^k) = 7*wordCost k x := by
  have hs : wordCost k (x+2^k) = wordCost k x := by
    simp only [wordCost,same_count]
  have ht := (mult_lift k x 1).2
  simp only [mul_one] at ht
  rw [wordCost_step,wordCost_step,hs,← add_mul,ht]
  have he := mult_odd k x
  simp only [Nat.even_iff]
  split_ifs <;> first | rfl | omega

theorem wordCost_sum (k : ℕ) :
    ∑ j ∈ range (2^k), wordCost k (j+1) = 7^k := by
  induction k with
  | zero => simp [wordCost,oddCount]
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add,← sum_add_distrib,pow_succ',← ih,mul_sum]
    apply sum_congr rfl
    intro j _
    simpa only [show 2^k+j+1 = j+1+2^k by omega] using wordCost_pair k (j+1)

def steep (u : ℕ) := (range (2^(40*u))).filter (fun j => 22*u < oddCount (40*u) (j+1))

theorem steep_bound {B u : ℕ} (hu : 6*B ≤ u) :
    B * (steep u).card ≤ 2^(40*u) := by
  let A := 4^22 * 3^18
  have ha : 0 < A := by unfold A; positivity
  have hw : A^u * (steep u).card ≤ 7^(40*u) := by
    calc
      _ = ∑ _j ∈ steep u, A^u := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ j ∈ steep u, wordCost (40*u) (j+1) := by
        apply sum_le_sum
        intro j hj
        have hj' := (mem_filter.mp hj).2
        let e := oddCount (40*u) (j+1)
        have he : 22*u ≤ e := hj'.le
        have he' : e ≤ 40*u := oddCount_le _ _
        unfold A wordCost
        rw [mul_pow,← pow_mul,← pow_mul]
        change 4^(22*u)*3^(18*u) ≤ 4^e * 3^(40*u-e)
        calc
          _ = 4^(22*u) * 3^(e-22*u) * 3^(40*u-e) := by
            rw [mul_assoc,← pow_add,show e-22*u+(40*u-e) = 18*u by omega]
          _ ≤ 4^(22*u) * 4^(e-22*u) * 3^(40*u-e) := by gcongr; decide
          _ = _ := by rw [← pow_add,Nat.add_sub_of_le he]
      _ ≤ ∑ j ∈ range (2^(40*u)), wordCost (40*u) (j+1) :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := wordCost_sum _
  have h7 : ∀ n : ℕ, (n+6)*6^n ≤ 6*7^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,pow_succ]
      nlinarith [Nat.zero_le (n*6^n)]
  have hB : B*6^u ≤ 7^u := by
    have hi := (Nat.mul_le_mul_right (6^u) (show 6*B ≤ u+6 by omega)).trans (h7 u)
    rw [mul_assoc] at hi
    exact Nat.le_of_mul_le_mul_left hi (by decide)
  have hbase : 7*7^40 ≤ 6*A*2^40 := by unfold A; decide
  have hp := Nat.pow_le_pow_left hbase u
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul] at hp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 6^u*A^u)
  calc
    _ = B*6^u * (A^u*(steep u).card) := by ring
    _ ≤ 7^u * 7^(40*u) := Nat.mul_le_mul hB hw
    _ ≤ _ := hp

theorem height_bound (k x : ℕ) :
    2^k * (shortcutStep^[k] x + 1) ≤ mult k x * x + 3^k := by
  induction k with
  | zero => simp [mult]
  | succ k ih =>
    have h : 2 * (shortcutStep (shortcutStep^[k] x) + 1) ≤
        factor (shortcutStep^[k] x) * shortcutStep^[k] x + 3 := by
      simp only [factor,shortcutStep]
      split <;> omega
    have hp : (2:ℕ)^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
    rw [pow_succ,pow_succ,iterate_succ_apply',mult]
    have hu := Nat.mul_le_mul_left (2^k) h
    have hf := Nat.mul_le_mul_left (factor (shortcutStep^[k] x)) ih
    by_cases hh : Even (shortcutStep^[k] x)
    · simp only [factor,ite_eq_left hh] at hu hf ⊢
      nlinarith
    · simp only [factor,ite_eq_right hh] at hu hf ⊢
      nlinarith

theorem height_40 {x u : ℕ} (hx : x ≤ 2^(40*u)) (h : oddCount (40*u) x ≤ 22*u) :
    shortcutStep^[40*u] x ≤ 2^(35*u+1) := by
  have hm : mult (40*u) x ≤ 2^(35*u) := by
    rw [mult_eq_count]
    calc
      _ ≤ 3^(22*u) := Nat.pow_le_pow_right (by decide) h
      _ ≤ _ := by rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have hh : (3:ℕ)^(40*u) ≤ 2^(35*u) * 2^(40*u) := by
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(40*u))
  rw [pow_succ (2:ℕ) (35*u)]
  nlinarith [Nat.mul_le_mul hm hx,height_bound (40*u) x]

end CollatzConjecture.ATG.Hankel

/-!
# Height control for a chain of Syracuse blocks

In each block count only the odd steps. With nonincreasing block endpoints,
the maximum after an intermediate shortcut state is paid by two block
budgets, independently of the total number of blocks.
-/
namespace CollatzConjecture.ATG.Hankel
open Function
open Erdos1135.Tao

def RiseBand (d x y : ℕ) : Prop :=
  ∃ t : ℕ, shortcutStep^[t] x = y ∧ 2^t * y ≤ 2^(2*d) * x ∧
    ∀ i j : ℕ, i ≤ j → j ≤ t → shortcutStep^[j] x ≤ 2^d * shortcutStep^[i] x

theorem band_same (x : ℕ) : RiseBand 0 x x := by
  refine ⟨0,rfl,by simp,?_⟩
  intro i j hi hj
  have : i = j := by omega
  simp [this]

theorem band_step {d x : ℕ} (hx : shortcutStep x ≤ 2^d*x)
    (hs : 2 * shortcutStep x ≤ 2^(2*d)*x) :
    RiseBand d x (shortcutStep x) := by
  refine ⟨1,rfl,by simpa using hs,?_⟩
  intro i j hi hj
  rcases hi.eq_or_lt with h|h
  · subst i
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · rwa [show i = 0 by omega, show j = 1 by omega,iterate_zero, id_eq, iterate_one]

theorem band_concat {d e x y z : ℕ} (h : RiseBand d x y) (g : RiseBand e y z) :
    RiseBand (d+e) x z := by
  obtain ⟨t,ht,hc,h⟩ := h
  obtain ⟨s,hs,gc,g⟩ := g
  refine ⟨s+t,by rw [iterate_add_apply,ht,hs],?_,?_⟩
  · rw [pow_add,mul_add,pow_add]
    nlinarith only [Nat.mul_le_mul_left (2^t) gc, Nat.mul_le_mul_left (2^(2*e)) hc]
  intro i j hi hj
  have hf : ∀ a, t ≤ a → shortcutStep^[a] x = shortcutStep^[a-t] y := by
    intro a ha
    rw [← ht, ← iterate_add_apply,Nat.sub_add_cancel ha]
  rcases le_total j t with h1|h1
  · exact (h _ _ hi h1).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  rcases le_total t i with h2|h2
  · rw [hf i h2,hf j h1]
    exact (g (i-t) (j-t) (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · have hu := h _ _ h2 le_rfl
    rw [ht] at hu
    rw [hf j h1,add_comm d e,pow_add,mul_assoc]
    exact (g 0 (j-t) (by omega) (by omega)).trans (Nat.mul_le_mul_left _ hu)

theorem band_power (a x : ℕ) : RiseBand 0 (2^a*x) x := by
  induction a with
  | zero => simpa using band_same x
  | succ a ih =>
    rw [pow_succ',mul_assoc]
    have hh : shortcutStep (2*(2^a*x)) = 2^a*x := by
      rw [shortcutStep,ite_eq_left (show Even (2*(2^a*x)) from ⟨2^a*x,by omega⟩),
        Nat.mul_div_cancel_left _ (by omega)]
    have hr : RiseBand 0 (2*(2^a*x)) (2^a*x) := by
      have h := band_step (d := 0) (x := 2*(2^a*x)) (by rw [hh,pow_zero]; omega)
        (by rw [hh]; simp)
      rwa [hh] at h
    exact band_concat hr ih

theorem band_syracuse {x : ℕ} (hx : Odd x) : RiseBand 1 x (syracuse x) := by
  have hodd := Nat.not_even_iff_odd.mpr hx
  have hpos := hx.pos
  have hs : shortcutStep x ≤ 2^1*x := by
    rw [shortcutStep,ite_eq_right hodd,pow_one]
    omega
  have ha := two_pow_syracuseExponent_mul_syracuse x
  have hn := syracuseExponent_pos_of_odd hx
  let a := syracuseExponent x - 1
  have he : syracuseExponent x = a+1 := by dsimp [a]; omega
  rw [he,pow_succ',mul_assoc] at ha
  have hh : shortcutStep x = 2^a * syracuse x := by
    rw [shortcutStep,ite_eq_right hodd]
    omega
  have h := band_step hs (by norm_num at hs ⊢; omega)
  rw [hh] at h
  exact band_concat h (band_power a _)

theorem band_iterate {x : ℕ} (hx : Odd x) (d : ℕ) :
    RiseBand d x (syracuse^[d] x) := by
  induction d with
  | zero => exact band_same x
  | succ d ih =>
    rw [iterate_succ_apply']
    exact band_concat ih (band_syracuse (syracuse_iterate_odd_trajectory d x hx))

/-- An actual path to the anchor, with separate total and local budgets. -/
def Sheltered (a D b x : ℕ) : Prop :=
  ∃ t : ℕ, shortcutStep^[t] x = a ∧ 2^t * a ≤ 2^(2*b) * x ∧
    (∀ i ≤ t, shortcutStep^[i] x ≤ 2^D*x) ∧
    ∀ i j : ℕ, i ≤ j → j ≤ t → shortcutStep^[j] x ≤ 2^(2*D)*shortcutStep^[i] x

theorem sheltered_base (a D b : ℕ) : Sheltered a D b a := by
  refine ⟨0,rfl,?_,?_,?_⟩
  · simp only [pow_zero,one_mul]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · intro i hi
    rw [show i = 0 by omega,iterate_zero, id_eq]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · intro i j hi hj
    rw [show i = j by omega]
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem sheltered_prepend {a D b b' d x y : ℕ}
    (hy : Sheltered a D b y) (hxy : y ≤ x)
    (hd : d ≤ D) (hb : d+b ≤ b') (p : RiseBand d x y) : Sheltered a D b' x := by
  obtain ⟨t,ht,hc,h⟩ := p
  obtain ⟨s,ht',hc',hstart,hall⟩ := hy
  have hf : ∀ v, t ≤ v → shortcutStep^[v] x = shortcutStep^[v-t] y := by
    intro v hv
    rw [← ht, ← iterate_add_apply,Nat.sub_add_cancel hv]
  have hs : ∀ i j, i ≤ j → j ≤ t →
      shortcutStep^[j] x ≤ 2^D * shortcutStep^[i] x := by
    intro i j hi hj
    exact (h _ _ hi hj).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
  refine ⟨s+t,by rw [iterate_add_apply,ht,ht'],?_,?_,?_⟩
  · have hle : 2^(s+t)*a ≤ 2^(2*(d+b))*x := by
      rw [pow_add,mul_add,pow_add]
      nlinarith only [Nat.mul_le_mul_left (2^t) hc', Nat.mul_le_mul_left (2^(2*b)) hc]
    exact hle.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro i hi
    rcases le_total i t with hi'|hi'
    · exact hs 0 i (by omega) hi'
    · rw [hf i hi']
      exact (hstart _ (by omega)).trans (Nat.mul_le_mul_left _ hxy)
  · intro i j hi hj
    rcases le_total j t with hj'|hj'
    · exact (hs i j hi hj').trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (show D ≤ 2*D by omega)))
    rw [hf j hj']
    rcases le_total t i with he|he
    · rw [hf i he]
      exact hall _ _ (by omega) (by omega)
    · have hu := hs i t he le_rfl
      rw [ht] at hu
      rw [two_mul,pow_add,mul_assoc]
      exact (hstart _ (by omega)).trans (Nat.mul_le_mul_left _ hu)

end CollatzConjecture.ATG.Hankel

/-!
# A bound for every block on Mazur's selected paths

The unit-child growth inequality gives 36 bits of root growth per
one-unit increase in the floor.  The last edge need only be nondecreasing
when read backwards.  Thus a path from a source below 2^(40u) to a fixed
seed is a concatenation of blocks of uniformly controlled odd depth.
-/
namespace CollatzConjecture.ATG.Hankel
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Function

local notation "Packet" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem packet_low (U : Packet) :
    ∀ i, 16^U.floor ≤ U.state.root i := fun i =>
  (Nat.pow_le_pow_right (by decide) (U.floor_le_base i)).trans (U.state.rootLower i)

theorem unit_factor {b : ℕ} (hb : 200 ≤ b) :
    4 * 3^b * 2^(36*(b/100)) ≤ 4^b := by
  let j := b/100
  let a := b%100
  have he : b = 100*j+a := by dsimp [j,a]; omega
  have h4 : 4 ≤ 4^j := by
    have h1 : 1 ≤ j := by dsimp [j]; omega
    exact (show 4 = 4^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) h1)
  have hbase : (4:ℕ)*3^100*2^36 ≤ 4^100 := by decide
  have hp := Nat.pow_le_pow_left hbase j
  change 4*3^b*2^(36*j) ≤ 4^b
  rw [he,pow_add,pow_add,pow_mul,pow_mul,pow_mul]
  calc
    _ ≤ 4^j * ((3^100)^j*4^a) * (2^36)^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h4
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)))
    _ = (4*3^100*2^36)^j*4^a := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem packet_grow (U : Packet) (K : ℕ) (z : (U.next K).state.Label) :
    2^(36*(U.floor/100)) *
      U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) ≤
    (U.next K).state.root z := by
  let x := U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z)
  have h : 4^U.floor * x ≤ 4*3^U.floor*(U.next K).state.root z :=
    ndGeom2PredictableRootSideUnitChildIncidence_fourPow_mul_parent_le_four_mul_threePow_mul_source
      U.state.root_odd (by have := U.floor_twoHundred; omega) (packet_low U) z
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*3^U.floor)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right x (unit_factor U.floor_twoHundred)).trans h

def FloorPaid (m : ℕ) (U : Packet) : Prop :=
  ∀ i, 2^(36*U.floor) ≤ 2^(36*m) * U.state.root i

theorem floor_step {m : ℕ} {U : Packet} (h : FloorPaid m U) (K : ℕ) :
    FloorPaid m (U.next K) := by
  intro z
  let x := U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z)
  rw [show (U.next K).floor = U.floor + U.floor / 100 by rfl, mul_add,pow_add]
  calc
    _ ≤ 2^(36*m)*x * 2^(36*(U.floor/100)) := Nat.mul_le_mul_right _ (h _)
    _ = 2^(36*m)*(2^(36*(U.floor/100))*x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (packet_grow U K z)

theorem floor_chain {U : Packet} (cap : ℕ → ℕ) (n : ℕ) :
    FloorPaid U.floor (U.forwardIterate cap n) := by
  rw [forwardIterate_eq_iterate]
  induction n with
  | zero => exact fun i => Nat.le_mul_of_pos_right _ (U.state.root_odd i).pos
  | succ n ih => exact floor_step ih (cap n)

theorem edge_mono (U : Packet) {shift : U.state.Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      U.state.Label U.state.root (fun _ => U.floor) shift K) :
    U.state.root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) ≤
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z := by
  have hb := U.floor_twoHundred
  exact (U.state.rootSideRootUpper _).le.trans
    ((Nat.pow_le_pow_right (by decide) (show U.state.base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) + 1 ≤
      U.state.base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) +
        U.floor/100 by omega)).trans
      (ndGeom2RootSideCommonFloorShifted_sourceLower U.state.root_odd hb
        U.floor_le_base U.state.rootLower z))

theorem edge_shelter {U : Packet} {shift : U.state.Label → ℕ} {a D k b b' : ℕ}
    (h : ∀ i, Sheltered a D b (U.state.root i)) (hd : 2*U.floor+1 ≤ D)
    (hb : 2*U.floor+1+b ≤ b')
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      U.state.Label U.state.root (fun _ => U.floor) shift k) :
    Sheltered a D b' (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  have h9 : ∀ _i : U.state.Label, 9 ≤ U.floor := fun _ => by
    have := U.floor_twoHundred
    omega
  have hx := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
    U.state.root_odd h9 (packet_low U) z
  have ht := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate
    U.state.root_odd h9 (packet_low U) z
  have hp := band_iterate hx (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
  rw [ht] at hp
  have hdepth := ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z)
  exact sheltered_prepend (h _) (edge_mono U z) (hdepth.trans hd) (by omega) hp

theorem sheltered_chain (U : Packet) (cap : ℕ → ℕ) (n a D : ℕ)
    (h : ∀ i, U.state.root i = a) (hd : 2*(U.forwardIterate cap n).floor+1 ≤ D) :
    ∀ i, Sheltered a D (401*(U.forwardIterate cap n).floor) ((U.forwardIterate cap n).state.root i) := by
  rw [forwardIterate_eq_iterate] at hd ⊢
  induction n with
  | zero =>
    intro i
    change Sheltered a D _ (U.state.root i)
    rw [h i]
    exact sheltered_base _ _ _
  | succ n ih =>
    let V := U.iterate cap n
    have he : 2*V.floor+1 ≤ D := by
      change 2*(V.floor + V.floor/100)+1 ≤ D at hd
      omega
    intro z
    have hb : 2*V.floor+1+401*V.floor ≤ 401*(V.next (cap n)).floor := by
      change _ ≤ 401*(V.floor+V.floor/100)
      have := V.floor_twoHundred
      omega
    exact edge_shelter (U := V) (ih he) he hb
      (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)

theorem terminal_shelter (U : Packet) (cap : ℕ → ℕ) (n a u : ℕ)
    (hu : 10*U.floor + 20 ≤ u)
    (h : ∀ i, U.state.root i = a)
    {shift : (U.forwardIterate cap n).state.Label → ℕ} {k : ℕ}
    (z : U.FullTerminalAt cap n shift k)
    (hy : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z < 2^(40*u)) :
    ∃ D, 2*D+2 ≤ 5*u ∧ Sheltered a D (500*u)
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  let V := U.forwardIterate cap n
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  have hx : V.state.root i ≤ 2^(40*u) := (edge_mono V z).trans hy.le
  have hf : 2^(36*V.floor) ≤ 2^(36*U.floor + 40*u) := by
    rw [pow_add]
    exact (floor_chain (U := U) cap n i).trans (Nat.mul_le_mul_left _ hx)
  have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hf
  refine ⟨2*V.floor+1,by omega,?_⟩
  have h' : 2*V.floor+1+401*V.floor ≤ 500*u := by omega
  exact edge_shelter (U := V) (sheltered_chain U cap n a _ h le_rfl) le_rfl h' z

end CollatzConjecture.ATG.Hankel

/-!
# A positive fraction of starts reaches a single anchor with controlled rises

Portions below adapt Lech Mazur, Positive Lower Density of Collatz Predecessors,
copyright 2026 Lech Mazur, under Apache-2.0, via the Collatz low-clocks authors
(2026), port 2d8cad26.  See lean/attribution.  The shared lemma names in
GeneralTargetPredecessorCount and GeneralTargetPositiveDensity identify the
two source proofs.  This adaptation counts a restricted set *before* enlarging
the terminal sources to the full predecessor set.  The path height and time
conclusions and their use for boundedness are additional.
-/
namespace CollatzConjecture.ATG.Hankel
open Erdos1135
open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open Finset Function

open scoped Classical in
noncomputable def shelteredStarts (a u : ℕ) : Finset ℕ :=
  (range (2^(40*u))).filter fun j =>
    ∃ D, 2*D+2 ≤ 5*u ∧ Sheltered a D (500*u) (j+1)

theorem sheltered_source_count
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (a : ℕ)
    (hroot : ∀ i, U.state.root i = a)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (cap : ℕ → ℕ) {e L : ℕ} (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ L * (n + 1))
    {eta : ℝ} (hP : 0 < U.parentSourcePotential)
    (N H : ℕ) (hN : 1000000000 * (e + L + 3) ≤ N)
    (hH : ∀ i : (U.iterate cap N).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.iterate cap N).floor
        ((U.iterate cap N).state.root i) ≤ H)
    (hmass : ∀ n, N ≤ n →
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n (V.fullTerminalShift X hX hi) 1) :
    ∀ u : ℕ, 10*U.floor + 20 ≤ u → 32 * (H + 1) ≤ 2^(40*u) →
      eta / (32 * U.parentSourcePotential) * (↑(2^(40*u) : ℕ) : ℝ) ≤
        ((shelteredStarts a u).card : ℝ) := by
  classical
  intro u hu hY
  let Y : ℕ := 2^(40*u)
  have hYlarge : 32 * ((H : ℝ) + 1) ≤ Y := by exact_mod_cast hY
  let X := (Y : ℝ) / 32
  have hX : 0 < X := by dsimp [X]; have := Nat.cast_nonneg (α := ℝ) H; linarith
  have hHX : (H : ℝ) < X := by dsimp [X]; linarith
  obtain ⟨n, hn, hi⟩ := U.exists_unstopped_generation_all_intervals_contain he cap hcap
    N hN X (fun i => (hH i).trans_lt hHX)
  have hif : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) := by
    rw [U.forwardIterate_eq_iterate cap n]
    exact hi
  let V := U.forwardIterate cap n
  let shift := V.fullTerminalShift X hX hif
  let _ := V.state.labelFintype
  let sources := U.fullGoodCoreTerminalSources cap ndRootCoreWidth n shift 1
  have hm : eta ≤ U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 :=
    hmass n hn X hX hif
  have hwindow : ∀ z : U.FullTerminalAt cap n shift 1,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X :=
    fun z => V.fullTerminal_source_window X hX hif z
  have hrange : sources ⊆ Finset.range Y := by
    intro source hs
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
    have h := (hwindow z).2
    have hlt : (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < Y := by
      dsimp [X] at h
      linarith
    exact Finset.mem_range.mpr (by exact_mod_cast hlt)
  have hcard : sources.card ≤ (shelteredStarts a u).card := by
    have hpos : ∀ x ∈ sources, 0 < x := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact (U.fullTerminalPath cap n shift 1 z).sourceOdd.pos
    apply card_le_card_of_injOn (fun x => x-1)
    · intro x hx
      have hp := hpos x hx
      have ht := mem_range.mp (hrange hx)
      change x-1 ∈ shelteredStarts a u
      rw [shelteredStarts,mem_filter,Nat.sub_add_cancel hp]
      refine ⟨mem_range.mpr (by change x-1 < Y; omega),?_⟩
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact terminal_shelter U cap n a u hu hroot z ht
    · intro x hx y hy e
      have hx' := hpos x hx
      have hy' := hpos y hy
      dsimp at e
      omega
  have hcharge := U.fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card_of_nonreturningSeed
    cap ndRootCoreWidth n shift 1 hseed X hX (fun z => (hwindow z).1)
  have hcount : X * U.fullGoodCoreTerminalMass cap ndRootCoreWidth n shift 1 ≤
      U.parentSourcePotential * ((shelteredStarts a u).card : ℝ) :=
    hcharge.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hP.le)
  have htotal := (mul_le_mul_of_nonneg_left hm hX.le).trans hcount
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * U.parentSourcePotential)).2
  dsimp [X,Y] at htotal
  nlinarith only [htotal]

theorem sheltered_anchor {a : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a) :
    ∃ r : ℕ, 0 < r ∧ Erdos1135.Reaches r a ∧
      ∃ c : ℝ, 0 < c ∧ ∃ u₀ : ℕ, ∀ u ≥ u₀,
        c * (↑(2^(40*u) : ℕ) : ℝ) ≤ ((shelteredStarts r u).card : ℝ) := by
  let b : ℕ := 2 ^ 80
  let C : ℕ := explicitSyracuseMixingCoefficient
  let N := explicitLogarithmicSeedGeneration b C
  let Nmark := explicitLogarithmicGoodMarkedStart b C N
  have hmix : Tao.syracFineScaleMixingAt 6 (C : ℝ) := explicitSyracuseMixing_six
  obtain ⟨r, hr, hl, ht, hnonreturn, _hunit, hgood⟩ :=
    exists_generalTarget_uniform_twoThirds_seed ha hthree (b := b) le_rfl C hmix
      (N := N) le_rfl
  have hb200 : 200 ≤ b := by dsimp [b]; norm_num
  let U := ndRootCoreSingletonState b r hb200 hr hl
  let cap := fun j : ℕ => 16 + j / 100
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hcap : ∀ j, cap j ≤ 17 * (j + 1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i :=
    fun _ => hnonreturn
  have hP : U.parentSourcePotential = (r : ℝ) := by
    change ndGeom2PredictableRootSideParentSourcePotential (Finset.univ : Finset Unit)
      (fun _ => (1 : ℝ)) (fun _ => r) = _
    simp [ndGeom2PredictableRootSideParentSourcePotential]
  have hPpos : 0 < U.parentSourcePotential := by rw [hP]; exact_mod_cast hr.pos
  let m : ℕ := 132 * r * C + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmdef : (m : ℝ) = 132 * (r : ℝ) * (C : ℝ) + 1 := by
    dsimp [m]
    push_cast
    ring
  have hsquare : 88 * U.parentSourcePotential * (C : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) ^ 2 := by
    rw [hP]
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  have hquadratic : ndExplicitQuadraticMixingAt (C : ℝ) m :=
    explicitMixing_quadratic (Nat.cast_nonneg C) hmix hm
  let J := Nmark + 2 * m + 20 * 10 ^ 9
  let H := ndExplicitRootIntervalHeight b 17 r J
  let eta : ℝ := 9 * (2 / 3 : ℝ) / (16 * ((3 ^ m : ℕ) : ℝ))
  have heta : 0 < eta := by dsimp [eta]; positivity
  refine ⟨r,hr.pos,ht,eta / (32 * U.parentSourcePotential),by positivity,
    32 * (H + 1) + 10*U.floor + 20,?_⟩
  intro u hu
  have hbig := Nat.lt_two_pow_self (n := 40*u)
  refine sheltered_source_count U r (fun _ => rfl) hseed cap he hcap hPpos J H
    (by dsimp [J]; omega)
    (fun i => U.iterate_physicalIntervalMax_le_explicit cap 17 r hcap (fun _ => le_rfl) J i)
    ?_ u (by omega) (by omega)
  intro n hn V X hX hi
  have hroom := U.explicitConductor_quarter_room cap m n (by dsimp [J] at hn; omega)
  exact U.fullGoodCoreTerminalMass_ge_of_square_budget_and_height_of_nonreturningSeed
    cap ndRootCoreWidth n (cap n) m ((U.forwardIterate cap n).floor / 4)
    hm hroom.1 hroom.2 hseed (Nat.cast_nonneg C) hquadratic (by norm_num)
    hsquare (3 ^ m) (by positivity) (unitReferenceDensity_finite_upper m)
    X hX hi (hgood n (by dsimp [J] at hn; omega) X hX hi)

end CollatzConjecture.ATG.Hankel

/-!
# A common first exit value within a short range of clocks

Each Boolean test can be evaluated on finite data. A first exit from a positive
start below the cap occurs by step L, if it occurs at all.
-/
namespace CollatzConjecture.ATG.Hankel
open Function Finset

def firstExit (L y t x : ℕ) : Bool :=
  decide (L < y ∧ shortcutStep^[t] x = y ∧ ∀ i : Fin t, shortcutStep^[i.val] x ≤ L)

theorem exit_spec (L y t x : ℕ) : firstExit L y t x = true ↔
    L < y ∧ shortcutStep^[t] x = y ∧ ∀ i < t, shortcutStep^[i] x ≤ L := by
  rw [firstExit,decide_eq_true_eq]
  exact ⟨fun ⟨h,g,w⟩ => ⟨h,g,fun i hi => w ⟨i,hi⟩⟩,
    fun ⟨h,g,w⟩ => ⟨h,g,fun i => w i.val i.isLt⟩⟩

def missBlock (L k y j x : ℕ) : Bool :=
  !decide (∃ i : Fin (27*k+1), k < j+i.val ∧ firstExit L y (j+i.val) x = true)

theorem exits_of_unbounded {x : ℕ} (h : HasUnboundedOrbit x) (L : ℕ) :
    ∃ y j, firstExit L y j x = true := by
  have h' : ∃ i, L < shortcutStep^[i] x := by
    obtain ⟨i,hi⟩ := h (2*L)
    obtain ⟨a,ha|ha⟩ := compare_steps x i <;> exact ⟨a,by omega⟩
  let j := Nat.find h'
  refine ⟨_,j,(exit_spec _ _ _ _).mpr ⟨Nat.find_spec h',rfl,?_⟩⟩
  exact fun i hi => le_of_not_gt (Nat.find_min h' hi)

theorem exit_before_cap {L y t x : ℕ} (hx : 0 < x)
    (he : firstExit L y t x = true) : t ≤ L := by
  by_contra! ht
  obtain ⟨hl,hy,_⟩ := (exit_spec _ _ _ _).mp he
  have hp : 0 < shortcutStep^[t] x := shortcut_pos hx _
  have hstay : stayBit L x = true := by
    unfold stayBit
    simp only [decide_eq_true_eq]
    intro i
    exact ((exit_spec _ _ _ _).mp he).2.2 _ (by have := i.isLt; omega)
  have := (stay_spec L hx).mp hstay t
  omega

theorem exit_transfer {x a L y j t : ℕ} (ha : shortcutStep^[t] x = a)
    (hs : safePrefix L t x) (he : firstExit L y j a = true) :
    firstExit L y (j+t) x = true := by
  obtain ⟨hl,hy,h⟩ := (exit_spec _ _ _ _).mp he
  refine (exit_spec _ _ _ _).mpr ⟨hl,by rw [iterate_add_apply,ha,hy],?_⟩
  intro i hi
  rcases le_total i t with hi'|hi'
  · exact hs _ hi'
  · have hf := h (i-t) (by omega)
    rwa [← ha,← iterate_add_apply,Nat.sub_add_cancel hi'] at hf

theorem halve_to (s x : ℕ) : shortcutStep^[s] (2^s*x) = x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply,shortcutStep,
      ite_eq_left (show Even (2*(2^s*x)) from ⟨2^s*x,by omega⟩),
        Nat.mul_div_cancel_left _ (by omega)]
    exact ih

theorem anchor_hit {x a L u D : ℕ} (ha : 0 < a)
    (hs : Sheltered a D (500*u) x) (hd : 2*D+2 ≤ 5*u)
    (hx : x ≤ 2^(40*u)) (hl : 2^(40*u) ≤ L)
    (hp : safePrefix L (40*u) x) (ho : oddCount (40*u) x ≤ 22*u) :
    ∃ t ≤ 26*(40*u), shortcutStep^[t] x = a ∧ safePrefix L t x := by
  obtain ⟨t,he,hc,_,hf⟩ := hs
  have htime : (2:ℕ)^t ≤ 2^(2*(500*u)+40*u) := by
    rw [pow_add]
    exact (Nat.le_mul_of_pos_right _ ha).trans (hc.trans (Nat.mul_le_mul_left _ hx))
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp htime
  refine ⟨t,by omega,he,?_⟩
  intro i hi
  rcases le_total i (40*u) with h|h
  · exact hp _ h
  · refine (hf _ _ h hi).trans ((Nat.mul_le_mul_left _ (height_40 hx ho)).trans ?_)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 2*D+(35*u+1) ≤ 40*u by omega)).trans hl

theorem mark_lift {x a L u s y j : ℕ} (ha : 0 < a)
    (he : firstExit L y j a = true)
    (hx : 0 < x) (hy : x ≤ 2^(40*u))
    (hl : 3*2^(40*u+s) ≤ L) (hs : safePrefix L (40*u) x)
    (ho : oddCount (40*u) x ≤ 22*u)
    (h : ∃ D, 2*D+2 ≤ 5*u ∧ Sheltered a D (500*u) x) :
    liftBit (2^(40*u+s)) (missBlock L (40*u+s) y j) x = false := by
  obtain ⟨D,hd,h⟩ := h
  have hbase : 2^(40*u) ≤ L := by
    have hle : (2:ℕ)^(40*u) ≤ 2^(40*u+s) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨r,hr,har,hpr⟩ := anchor_hit ha h hd hy hbase hs ho
  have hmul : 2^s*x ≤ 2^(40*u+s) := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul_left _ hy
  have hp : 0 < 2^s*x := by positivity
  have hk : 2^(40*u+s) < (2^(40*u+s)+1)*(2^s*x) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hp)
  obtain ⟨_,hlo,hhi,_⟩ := liftTime_spec (fun _ => false) (fun _ _ _ => rfl) hp hmul hk rfl
  let t := liftTime (2^(40*u+s)) (2^s*x)
  have h0 : 2^(40*u+s) ≤ 2^(s+t)*x := by rwa [add_comm s t,pow_add (2:ℕ) t s,mul_assoc]
  have h1 : 2^(s+t)*x < 2*2^(40*u+s) := by rwa [add_comm s t,pow_add,mul_assoc]
  have h2 : 2^(s+t)*x ≤ L := by omega
  have ht : s+t ≤ 40*u+s := by
    have hpow : (2:ℕ)^(s+t) < 2^(40*u+s+1) := by
      rw [pow_succ']
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hx) h1
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)
  have hsmall : x ≤ L := hy.trans hbase
  have hpre : safePrefix L (s+t) (2^(s+t)*x) := by
    exact fun i hi => safe_shift (s+t) hs h2 i (by omega)
  have hey := exit_transfer (halve_to (s+t) x) hpre (exit_transfer har hpr he)
  rw [Nat.add_assoc] at hey
  have hlate : 40*u+s < j+(r+(s+t)) := by
    by_contra! hlt
    have ht' := safe_shift (s+t) hs h2 (j+(r+(s+t))) (by omega)
    obtain ⟨hLy,hx',_⟩ := (exit_spec _ _ _ _).mp hey
    omega
  apply (liftBit_off _ _ _).mpr
  refine ⟨s+t,h0,h1,?_⟩
  simp only [missBlock,Bool.not_eq_false',decide_eq_true_eq]
  exact ⟨⟨r+(s+t),by omega⟩,hlate,hey⟩

end CollatzConjecture.ATG.Hankel

/-!
# A finite common endpoint and clock test for the boundedness obligation

At each scale one may choose any L ≥ 3X. It suffices for every entry of a
table indexed by an exit value and a clock interval of 27k+1 steps to have
small mass. No assumptions about the existence or type of cycles are used.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Function

def SmallExitBlocks : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ k L : ℕ, M ≤ k ∧ 3*2^k ≤ L ∧
    ∀ y j : ℕ, L < y → y ≤ 2*L → j ≤ L →
    RelativeAt (missBlock L k y j) (2^k) ε

theorem first_exit_range {x y j L : ℕ} (hx : x ≤ L)
    (he : firstExit L y j x = true) : L < y ∧ y ≤ 2*L := by
  obtain ⟨hl,hx',hpre⟩ := (exit_spec _ _ _ _).mp he
  refine ⟨hl,?_⟩
  cases j with
  | zero => simp at hx'; omega
  | succ i =>
    have hv := hpre i (by omega)
    rw [iterate_succ_apply',shortcutStep] at hx'
    split at hx' <;> omega

theorem sheltered_mass {δ : ℝ} {a u L B s : ℕ} (ha : 0 < a)
    (hb : 4 < (B:ℝ)*δ) (hu : 6*B ≤ u) (hs : B ≤ s)
    (hl : 3*2^(40*u+s) ≤ L)
    (hm : δ * (↑(2^(40*u) : ℕ) : ℝ) ≤ ((shelteredStarts a u).card : ℝ))
    {y j : ℕ} (he : firstExit L y j a = true) :
    ∃ S : Finset ℕ, (∀ i ∈ S, i < 2^(40*u+s) ∧
       liftBit (2^(40*u+s)) (missBlock L (40*u+s) y j) (i+1) = false) ∧
      δ / (2*(2:ℝ)^s) ≤ (S.card : ℝ) / (↑(2^(40*u+s) : ℕ) : ℝ) := by
  classical
  let U := shelteredStarts a u
  let S := U \ (steep u ∪ early L (40*u))
  refine ⟨S,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
    obtain ⟨h0,h1⟩ := mem_filter.mp hi
    have hx := mem_range.mp h0
    have ht : oddCount (40*u) (i+1) ≤ 22*u := le_of_not_gt fun h =>
      hno (mem_union_left _ (mem_filter.mpr ⟨h0,h⟩))
    have hp : safePrefix L (40*u) (i+1) := by
      by_contra hh
      exact hno (mem_union_right _ (mem_filter.mpr ⟨h0,hh⟩))
    exact ⟨lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)),
      mark_lift ha he (by omega) hx hl hp ht h1⟩
  have hcap : (B+1)*2^(40*u) ≤ L := by
    have hle : B+1 ≤ 2^s := by have := Nat.lt_two_pow_self (n := s); omega
    rw [pow_add] at hl
    nlinarith [Nat.mul_le_mul_right (2^(40*u)) hle]
  have hE : (B:ℝ) * (early L (40*u)).card ≤ (2:ℝ)^(40*u) := by
    exact_mod_cast early_bound hcap
  have hT : (B:ℝ) * (steep u).card ≤ (2:ℝ)^(40*u) := by
    exact_mod_cast steep_bound hu
  have hU : (U.card : ℝ) ≤ S.card + ((steep u).card : ℝ) + (early L (40*u)).card := by
    have hsub : U ⊆ S ∪ (steep u ∪ early L (40*u)) := by
      intro x hx
      by_cases e : x ∈ steep u ∪ early L (40*u)
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
    rw [add_assoc]
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have hb' : 0 < (B:ℝ) := by
    have hz : 0 < B := Nat.pos_of_ne_zero fun e => by rw [e] at hb; norm_num at hb
    positivity
  have hU' : δ*(2:ℝ)^(40*u) ≤ U.card := by push_cast at hm; exact hm
  have hS : δ * (2:ℝ)^(40*u) ≤ 2*S.card := by
    apply le_of_mul_le_mul_left _ hb'
    nlinarith only [hE,hT,mul_le_mul_of_nonneg_left (hU'.trans hU) hb'.le,
      mul_lt_mul_of_pos_right hb (by positivity : 0 < (2:ℝ)^(40*u))]
  push_cast
  rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ (2:ℝ)^s)]

theorem unit_step {x : ℕ} (hx : 0 < x) :
    ∃ i, 0 < collatzStep^[i] x ∧ ¬3 ∣ collatzStep^[i] x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : Even x
    · have := Nat.even_iff.mp h
      obtain ⟨i,hi⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨i+1,?_⟩
      rwa [iterate_succ_apply,collatzStep,ite_eq_left h]
    · refine ⟨1,?_⟩
      rw [iterate_one,collatzStep,ite_eq_right h,Nat.dvd_iff_mod_eq_zero]
      omega

theorem stay_of_small_exit_blocks (h : SmallExitBlocks) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hu
  have hd := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hu
  obtain ⟨i,hi,hthree⟩ := unit_step hn
  obtain ⟨a,ha,⟨r,hr⟩,δ,hδ,u₀,hm⟩ := sheltered_anchor hi hthree
  have ha' : HasUnboundedOrbit a := by
    intro R
    obtain ⟨t,ht⟩ := hasUnboundedOrbit_iterate hd i R
    exact ⟨t+r,by rwa [iterate_add_apply,hr]⟩
  obtain ⟨B,hB⟩ := exists_nat_gt (4/δ)
  have hb : 4 < (B:ℝ)*δ := (div_lt_iff₀ hδ).mp hB
  obtain ⟨K,hk,hK⟩ := pick_K (by positivity : 0 < δ / (2*(2:ℝ)^(B+40)))
  have hkpos : 0 < K := by omega
  obtain ⟨k,L,hk',hl,hs⟩ := h (1 / (4*(K : ℝ)^4)) (by positivity) (40*(6*B+u₀)+B+K^2+a)
  have hx : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨y,j,he⟩ := exits_of_unbounded ha' L
  obtain ⟨hy,hy'⟩ := first_exit_range (by omega) he
  have hsmall := hs y j hy hy' (exit_before_cap ha he)
  let u := (k-B)/40
  let s := k-40*u
  have hk0 : 40*u+s = k := by dsimp [s,u]; omega
  have hu : 6*B+u₀ ≤ u := by dsimp [u]; omega
  have hs' : B ≤ s ∧ s ≤ B+40 := by dsimp [s,u]; omega
  rw [← hk0] at hl hsmall
  obtain ⟨S,hS,hrate⟩ := sheltered_mass ha hb (by omega : 6*B ≤ u)
    hs'.1 hl (hm u (by omega)) he
  have hK' : 3 < (K:ℝ) * (δ / (2*(2:ℝ)^s)) := by
    refine hK.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hs'.2) (by norm_num))
  refine relative_contradiction hk hK' (by rw [hk0]; omega)
    _ (liftBit_double _ _) S hS hrate ?_
  exact le_trans (by exact_mod_cast liftBit_errors (2^(40*u+s)) (missBlock L (40*u+s) y j)) hsmall

end CollatzConjecture.ATG.Hankel
