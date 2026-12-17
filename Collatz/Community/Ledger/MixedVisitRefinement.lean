import Collatz.Community.Ledger.OddForkBridge

/- Arbitrary mixed prefixes. The visitor can arrive at a prescribed
   endpoint after any mixture of odd departures and halvings. Its source
   can be forced below any prescribed dyadic fraction of the original.
   We keep all specified binary and ternary digits. -/
namespace CollatzConjecture.MixedVisitRefinement
open Function
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The last reverse odd step need not preserve the option of another
    reverse step. This saves two steps in the bound. -/
private theorem finish {y D : ℕ} (hy : y%3≠0) (hd : 0<D) :
    ∃ L w, L+2≤4*D ∧ shortcutStep^[L] w=y ∧ shortcutOddCount L w=D := by
  obtain ⟨r,x,hr,hx,ht,hc⟩ := OddForkBridge.inverse hy (D-1)
  have aux : ∃ b v : ℕ, b≤1 ∧ 3*v+1=2*(2^b*x) := by
    by_cases h : x%3=2
    · exact ⟨0,(2*x-1)/3,by decide,by simp; omega⟩
    · exact ⟨1,(4*x-1)/3,by decide,by norm_num; omega⟩
  obtain ⟨b,v,hb,he⟩ := aux
  have ho : v%2=1 := by omega
  have hf : shortcutStep v=2^b*x := by rw [shortcutStep_of_mod_two_eq_one ho,he]; omega
  refine ⟨b+r+1,v,by omega,?_,?_⟩
  · rw [iterate_succ_apply,hf,add_comm b,iterate_add_apply,shortcutIterate_two_pow_mul,ht]
  · rw [shortcutOddCount_succ_mod,hf,ho,shortcutOddCount_iterate_add,
      shortcutOddCount_two_pow_mul,shortcutIterate_two_pow_mul,hc]; omega

/-- Once the first odd input has been visited, the endpoint is a unit
    modulo three for the ordinary positive shortcut map. -/
theorem unit {x h : ℕ} (hk : 0<shortcutOddCount h x) :
    (shortcutStep^[h] x)%3≠0 := by
  induction h generalizing x with
  | zero => simp [shortcutOddCount] at hk
  | succ h ih =>
    rw [shortcutOddCount_succ_mod] at hk
    rw [iterate_succ_apply]
    by_cases hx : x%2=0
    · exact ih (by omega)
    · apply shortcutIterate_mod_three_ne_zero
      rw [shortcutStep_of_mod_two_eq_one (by omega : x%2=1)]
      omega

/-- Using the whole-block identity avoids estimates on real orbit
    weights. The loss is less than one dyadic block of initial inputs. -/
theorem endpoint (n h : ℕ) : 2^h*(shortcutStep^[h] n+1) ≤
    3^shortcutOddCount h n * (n+2^h) := by
  have h0 : n < 2^h*(n/2^h+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div n (2^h)
    have := Nat.mod_lt n (by positivity : 0<2^h)
    omega
  have ht := (shortcutIterate_lt_slope_mul_iff _ _ _).mpr h0
  rw [shortcutSlope_eq_three_pow] at ht
  apply (Nat.mul_le_mul_left (2^h) (show shortcutStep^[h] n+1 ≤ _ from ht)).trans
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le n (2^h)) _

/-- Size comparison for any inverse lift of the doubled target. -/
private theorem small {n h k A L K d v W : ℕ} (hn : 2^h≤n)
    (hk : shortcutOddCount h n=k) (ht : shortcutStep^[L] W=2*shortcutStep^[h] n)
    (hc : shortcutOddCount L W=k+K) (hv : W+1=3^A*v)
    (hg : 2^(d+A+L+2)<2^h*3^(A+K)) : 2^d*(2^A*v)<n := by
  have hb := (shortcutIterate_add_one_bounds L W).1
  rw [shortcutSlope_eq_three_pow,hc,ht,hv] at hb
  have he := endpoint n h
  rw [hk] at he
  have hpos : 0<n := lt_of_lt_of_le (by positivity) hn
  apply Nat.lt_of_mul_lt_mul_left (a:=2^h*3^(A+K)*3^k)
  calc
    _ = 2^d*2^A*2^h*(3^(k+K)*(3^A*v)) := by simp only [pow_add]; ring
    _ ≤ 2^d*2^A*2^h*(2^L*(2*shortcutStep^[h] n+1)) := Nat.mul_le_mul_left _ hb
    _ ≤ 2^d*2^A*2^h*(2^L*(2*(shortcutStep^[h] n+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (2^d*2^A*2^L*2)*(2^h*(shortcutStep^[h] n+1)) := by ring
    _ ≤ (2^d*2^A*2^L*2)*(3^k*(n+2^h)) := Nat.mul_le_mul_left _ he
    _ ≤ (2^d*2^A*2^L*2)*(3^k*(n+n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _))
    _ = 2^(d+A+L+2)*(3^k*n) := by simp only [pow_add]; ring
    _ < 2^h*3^(A+K)*(3^k*n) := Nat.mul_lt_mul_of_pos_right hg (by positivity)
    _ = _ := by ring

private theorem offset (w B A : ℕ) :
    ∃ s, 0<s ∧ s≤3^A ∧ ∀ t, 3^A ∣ w+2^B*(s+3^A*t)+1 := by
  let M := 3^A
  let b := w+2^B+1
  have hp : 0<M := by unfold M; positivity
  have cp : Nat.Coprime (2^B) M :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder cp 0 ((M-1)*b)
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp hx
  have hh : b+2^B*v ≡ 0 [MOD M] := by
    rw [← hv]
    have h := hy.add_left b
    rw [show b+(M-1)*b=M*b by
      rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hp)]] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  refine ⟨v%M+1,by omega,Nat.mod_lt _ hp,?_⟩
  intro t
  have ht : v%M+M*t ≡ v [MOD M] :=
    (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm.trans (Nat.mod_mod _ _)
  have he := ((ht.mul_left (2^B)).add_left b).trans hh
  apply Nat.modEq_zero_iff_dvd.mp
  convert he using 1
  unfold b M
  ring

private theorem clock_bound {h k K L d : ℕ} (hk : 0<k) (hh : k≤h)
    (hl : L+2≤4*(k+K)) :
    let A := 2*d+5*K+6*k
    2^(d+A+L+2)<2^h*3^(A+K) := by
  intro A
  have hp : (2:ℕ)^(3*d+9*(K+k)) < 3^(2*d+6*(K+k)) := by
    rw [pow_add,pow_add 3,pow_mul,pow_mul,pow_mul,pow_mul]
    exact Nat.mul_lt_mul_of_le_of_lt
      (Nat.pow_le_pow_left (by decide : (2:ℕ)^3≤3^2) d)
      (Nat.pow_lt_pow_left (by decide : (2:ℕ)^9<3^6) (by omega)) (by positivity)
  have he : A+K=2*d+6*(K+k) := by unfold A; ring
  calc
    _ ≤ 2^(h+(3*d+9*(K+k))) := Nat.pow_le_pow_right (by decide) (by unfold A; omega)
    _ < _ := by rw [pow_add,he]; exact Nat.mul_lt_mul_of_pos_left hp (by positivity)

/-- Prescribe H binary digits and K ternary digits with a common
    representative r. Choose any endpoint h≤H after at least one odd step.
    An entire subprogression has visitors below n/2^d through its even edge.
    Its extra number of ternary digits depends on the odd count, not H. -/
theorem refine_class {H K h r k : ℕ} (hh : h≤H) (hk : 0<k)
    (hr : shortcutOddCount h r=k) (d : ℕ) :
    let A := 2*d+5*K+6*k
    ∃ s j, 0<s ∧ s≤3^A ∧ j+2≤2*d+9*K+10*k ∧
      ∀ t : ℕ, let n := r+2^H*3^K*(s+3^A*t)
        ∃ m : ℕ, 0 < m ∧ 2^d*m < n ∧ shortcutStep^[j] m=2*shortcutStep^[h] n ∧
          shortcutStep^[j+1] m=shortcutStep^[h] n := by
  intro A
  have hk' : k≤h := hr ▸ shortcutOddCount_le h r
  have hy : (2*shortcutStep^[h] r)%3≠0 := by
    have := unit (show 0 < shortcutOddCount h r by omega)
    omega
  obtain ⟨L,w,hL,ht,hc⟩ := finish (D:=k+K) hy (by omega)
  let B := L+(1+(H-h))
  obtain ⟨s,hs,hs',hd⟩ := offset w B A
  refine ⟨s,A+L,hs,hs',by unfold A; omega,?_⟩
  intro t n
  let u := s+3^A*t
  let W := w+2^B*u
  have hW : W=w+2^L*(2*(2^(H-h)*u)) := by unfold W B; simp only [pow_add]; ring
  have hn : n=r+2^h*(2^(H-h)*3^K*u) := by
    change r+2^H*3^K*u=_
    have he : 2^H=2^h*2^(H-h) := by rw [← pow_add,Nat.add_sub_of_le hh]
    rw [he]; ring
  have odd_add (f x y : ℕ) : shortcutOddCount f (x+2^f*y)=shortcutOddCount f x := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
    change 3^shortcutOddCount f (x+2^f*y)=3^shortcutOddCount f x
    rw [← shortcutSlope_eq_three_pow,← shortcutSlope_eq_three_pow,shortcutSlope_add_pow]
  have hn' : 2^h≤n := by
    rw [hn]
    have hu : 0<u := by unfold u; omega
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_left _ _)
  have hc' : shortcutOddCount L W=k+K := by rw [hW,odd_add,hc]
  have hr' : shortcutOddCount h n=k := by rw [hn,odd_add,hr]
  have ht' : shortcutStep^[L] W=2*shortcutStep^[h] n := by
    rw [hW,shortcutIterate_add_two_pow_mul,ht,hc,hn,shortcutIterate_add_two_pow_mul,hr]
    rw [pow_add]; ring
  obtain ⟨v,hv⟩ := hd t
  change W+1=3^A*v at hv
  have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have hm : 2 ≤ 2^A*v :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤A by unfold A; omega)).trans
      (Nat.le_mul_of_pos_right _ hvp)
  have hlo := small hn' hr' ht' hc' hv (clock_bound (d:=d) hk hk' hL)
  have he : shortcutStep^[A+L] (2^A*v-1)=2*shortcutStep^[h] n := by
    rw [add_comm,iterate_add_apply,shortcutIterate_two_pow_mul_sub_one,← hv,Nat.add_sub_cancel]
    exact ht'
  exact ⟨2^A*v-1,by omega,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hlo,he,by
      rw [iterate_succ_apply',he,shortcutStep_two_mul]⟩

/-- A sharper bound at the first odd step, using the fixed short
    negative path. It leaves room for 53 prescribed binary digits. -/
theorem first53 {b c : ℕ} (hb : b%2=1) (hc : 3 ∣ c) :
    ∃ n J, 0<n ∧ n<2^71 ∧ n ≡ b [MOD 2^53] ∧ n ≡ c [MOD 9] ∧ J≤18 ∧
      OddForkConstruction.Contact n 1 J ∧ MeetsSmaller n := by
  let cp : Nat.Coprime (2^53) 9 := by decide
  let a := Nat.chineseRemainder cp b c
  let r := a.val
  have hr : r < 2^53*9 := Nat.chineseRemainder_lt_mul cp b c (by decide) (by decide)
  have hr3 : 3 ∣ r := Nat.modEq_zero_iff_dvd.mp
    ((a.property.2.of_dvd (by decide : 3 ∣ 9)).trans (Nat.modEq_zero_iff_dvd.mpr hc))
  have hy : (4*r+1)%3≠0 := by omega
  obtain ⟨L,w,hL,ht,hk⟩ := finish (D:=2) hy (by decide)
  obtain ⟨s,hs,hs',hd⟩ := offset w (L+2+53) 9
  let n := r+2^53*9*s
  have hn : n=r+3^2*(2^53*s) := by unfold n; ring
  have hn2 : n ≡ b [MOD 2^53] := by
    have hh : n ≡ r [MOD 2^53] := by
      unfold n
      rw [mul_assoc]
      exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
    exact hh.trans a.property.1
  have hn3 : n ≡ c [MOD 9] := by
    have hh : n ≡ r [MOD 9] := by
      rw [hn]
      exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
    exact hh.trans a.property.2
  have hn' : 2^1 ∣ n+1 := by
    have h2 : n%2=1 := Eq.trans (hn2.of_dvd (by decide : 2 ∣ 2^53)) hb
    omega
  have hp4 : NegativePrefix.Path [true,true] 2 4 := .dbl (.dbl .root rfl) rfl
  have hp := NegativePrefix.Path.odd (v:=3) hp4 (by decide) rfl
  have hsize : 2^(9+L+2)<3^(9+2) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (show 9+L+2≤17 by omega)) (by decide)
  have hw : 3^9 ∣ w+2^(L+2)*(2^53*s)+1 := by
    rw [← mul_assoc,← pow_add]
    simpa using hd 0
  have hc' := OddForkBridge.bridge (e:=2) (h:=1) hp rfl (by decide) hn' hn
    (by ring : 4*r+1+3=2^2*(r+1)) ht hk (by decide) hsize hw
  exact ⟨n,_,by unfold n; positivity,by unfold n; omega,hn2,hn3,by omega,hc',hc'.smaller⟩

/-- Preserve all prefix counts, then take the pessimistic all-even
    continuation after step 53. -/
theorem survivor53 {b c : ℕ} (hb : b%2=1) (hc : 3 ∣ c)
    (safe : ∀ i, 0 < i → i ≤ 53 → 2^i<3^shortcutOddCount i b)
    (fuel : 45 ≤ shortcutOddCount 53 b) :
    ∃ n J, 0<n ∧ n<2^71 ∧ n ≡ b [MOD 2^53] ∧ n ≡ c [MOD 9] ∧ J≤18 ∧
      OddForkConstruction.Contact n 1 J ∧ MeetsSmaller n ∧
      (∀ i, 0 < i → i ≤ 71 → n < shortcutStep^[i] n) := by
  obtain ⟨n,J,hn,hu,hnb,hnc,hJ,ha,hm⟩ := first53 hb hc
  refine ⟨n,J,hn,hu,hnb,hnc,hJ,ha,hm,?_⟩
  have counts (i : ℕ) (hi : i ≤ 53) : shortcutOddCount i n=shortcutOddCount i b := by
    have hr : n%2^i=b%2^i := hnb.of_dvd (pow_dvd_pow 2 hi)
    have hmod (x : ℕ) : shortcutSlope i x = shortcutSlope i (x%2^i) := by
      have h := shortcutSlope_add_pow i (x%2^i) (x/2^i)
      rwa [Nat.mod_add_div] at h
    apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
    change 3^shortcutOddCount i n=3^shortcutOddCount i b
    rw [← shortcutSlope_eq_three_pow,← shortcutSlope_eq_three_pow,hmod n,hmod b,hr]
  intro i hi hil
  have hg : 2^i<3^shortcutOddCount i n := by
    by_cases hle : i ≤ 53
    · rw [counts i hle]; exact safe i hi hle
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 53 ≤ i by omega)
    have hk : 45 ≤ shortcutOddCount i n := by
      rw [hj,shortcutOddCount_iterate_add,counts 53 le_rfl]
      omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hil)
      (lt_of_lt_of_le (by decide : 2^71<3^45) (Nat.pow_le_pow_right (by decide) hk))
  have hx := shortcutSlope_mul_le_shortcutIterate i n
  rw [shortcutSlope_eq_three_pow] at hx
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right hg hn).trans_le hx)

#print axioms first53
#print axioms survivor53
#print axioms refine_class
end CollatzConjecture.MixedVisitRefinement

/- Count binary addresses symbolically, without tracing their integer
   representatives. Only nine columns of Pascal addition are needed. -/
namespace CollatzConjecture.MixedVisitTally
open Function Finset
set_option autoImplicit false
def gate (i e : ℕ) := decide (2^i < 3^(i-e) ∧ (i=35 → 0<e))
def ways : ℕ → ℕ → ℕ
  | 0,e => if e=0 then 1 else 0
  | i+1,e => if gate (i+1) e then ways i e + (if e=0 then 0 else ways i (e-1)) else 0
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
theorem ans : ((List.range 9).map (ways 53)).sum = 710789149 := by decide

def Valid (i e b : ℕ) : Prop :=
  b<2^i ∧ shortcutOddCount i b+e=i ∧
  (∀ j, 0 < j → j ≤ i → 2^j<3^shortcutOddCount j b) ∧
  (35 ≤ i → shortcutOddCount 35 b < 35)

noncomputable def cells (i e : ℕ) : Finset ℕ := by
  classical
  exact (range (2^i)).filter (Valid i e)

theorem mem {i e b : ℕ} : b ∈ cells i e ↔ Valid i e b := by
  classical
  simp only [cells,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

/-- The two lifts of b give opposite next parities. -/
def child (i d b : ℕ) :=
  if shortcutStep^[i] b % 2=d then b else b+2^i

private theorem child_mod {i b : ℕ} (d : ℕ) (hb : b<2^i) :
    child i d b % 2^i=b := by
  unfold child
  split_ifs
  · exact Nat.mod_eq_of_lt hb
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt hb]

private theorem bit {i d b : ℕ} (hd : d≤1) : shortcutStep^[i] (child i d b) % 2=d := by
  unfold child
  split_ifs with h
  · exact h
  have hs : shortcutSlope i b%2=1 := Nat.odd_iff.mp (shortcutSlope_odd i b)
  have ht : shortcutStep^[i] (b+2^i)=shortcutStep^[i] b+shortcutSlope i b := by
    simpa only [mul_one] using shortcutIterate_add_pow i b 1
  rw [ht]
  omega

private theorem next {i d e k b : ℕ} (hd : d≤1) (he : d+e=k+1)
    (hb : b ∈ cells i k) (hg : gate (i+1) e = true) :
    child i d b ∈ cells (i+1) e := by
  have h := mem.mp hb
  have hsame (j : ℕ) (hj : j ≤ i) :
      shortcutOddCount j (child i d b)=shortcutOddCount j b := by
    have hm : child i d b ≡ b [MOD 2^i] :=
      (child_mod d h.1).trans (Nat.mod_eq_of_lt h.1).symm
    have hm' : child i d b % 2^j=b%2^j := hm.of_dvd (pow_dvd_pow 2 hj)
    rw [←shortcutOddCount_mod_pow j (child i d b),hm',shortcutOddCount_mod_pow]
  have ht : shortcutOddCount (i+1) (child i d b)+e=i+1 := by
    rw [shortcutOddCount_succ_last,bit hd,hsame i le_rfl]
    have := h.2.1
    omega
  have hg' : 2^(i+1)<3^(i+1-e) ∧ (i+1=35 → 0<e) := of_decide_eq_true hg
  apply mem.mpr
  refine ⟨?_,ht,?_,?_⟩
  · have := h.1
    unfold child
    rw [pow_succ]
    split_ifs <;> omega
  · intro j hj hj'
    by_cases hji : j ≤ i
    · rw [hsame _ hji]
      exact h.2.2.1 j hj hji
    · rw [show j=i+1 by omega,show shortcutOddCount (i+1) (child i d b)=i+1-e by omega]
      exact hg'.1
  · intro h35
    by_cases hri : 35 ≤ i
    · rw [hsame _ hri]
      exact h.2.2.2 hri
    · have hi : i+1=35 := by omega
      have := hg'.2 hi
      rw [hi] at ht
      omega

private theorem child_card (i e d : ℕ) :
    ((cells i e).image (child i d)).card=(cells i e).card := by
  apply card_image_of_injOn
  intro b hb c hc h
  have he := congrArg (· % 2^i) h
  rwa [child_mod d (mem.mp hb).1,child_mod d (mem.mp hc).1] at he

theorem lower (i e : ℕ) : ways i e ≤ (cells i e).card := by
  induction i generalizing e with
  | zero =>
    rw [ways]
    split_ifs with h
    · subst e
      exact Finset.card_pos.mpr ⟨0,mem.mpr (by simp [Valid,shortcutOddCount]; intros; omega)⟩
    · omega
  | succ i ih =>
    rw [ways]
    split_ifs with h he
    · have ha : (cells i e).image (child i 1) ⊆ cells (i+1) e := by
        intro x hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        exact next (by decide) (by omega) hb h
      have ht := card_le_card ha
      rw [child_card] at ht
      exact (Nat.add_zero _).le.trans ((ih e).trans ht)
    · let A := (cells i e).image (child i 1)
      let B := (cells i (e-1)).image (child i 0)
      have hd : Disjoint A B := by
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        obtain ⟨c,hc,hcb⟩ := mem_image.mp hy
        have h0 := bit (b:=c) (i:=i) (by decide : 0≤1)
        rw [hcb,bit (by decide : 1≤1)] at h0
        omega
      have ha : A ∪ B ⊆ cells (i+1) e := by
        intro x hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact next (by decide) (by omega) hb h
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
          exact next (by decide) (by omega) hb h
      have ht := card_le_card ha
      rw [card_union_of_disjoint hd] at ht
      unfold A B at ht
      rw [child_card,child_card] at ht
      exact (Nat.add_le_add (ih _) (ih _)).trans ht
    · omega

noncomputable def addresses := (range 9).biUnion (cells 53)

theorem lower_addresses : 710789149 ≤ addresses.card := by
  have hd : (↑(range 9) : Set ℕ).PairwiseDisjoint (cells 53) := by
    intro e he d hd hne
    apply disjoint_left.mpr
    intro b h1 h2
    have h3 := (mem.mp h1).2.1
    have h4 := (mem.mp h2).2.1
    omega
  unfold addresses
  rw [card_biUnion hd]
  have ha : ∑ e ∈ range 9, ways 53 e = 710789149 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range,ans]
  rw [← ha]
  exact sum_le_sum (fun e _ => lower 53 e)

def Hit (n : ℕ) : Prop :=
  0<n ∧ n<2^71 ∧ 3 ∣ n ∧ ¬2^35 ∣ n+1 ∧
    (∀ i, 0 < i → i ≤ 71 → n < shortcutStep^[i] n) ∧
    (∃ J≤18, OddForkConstruction.Contact n 1 J) ∧ MeetsSmaller n

private theorem address {b : ℕ} (hb : b ∈ addresses) :
    b<2^53 ∧ b%2=1 ∧ shortcutOddCount 35 b<35 ∧ 45 ≤ shortcutOddCount 53 b ∧
      ∀ i, 0 < i → i ≤ 53 → 2^i<3^shortcutOddCount i b := by
  obtain ⟨e,he,hs⟩ := mem_biUnion.mp hb
  obtain ⟨hu,hc,hg,h35⟩ := mem.mp hs
  have := mem_range.mp he
  refine ⟨hu,?_,h35 (by decide),by omega,hg⟩
  have h1 := hg 1 (by decide) (by decide)
  by_contra! h
  have ha : shortcutOddCount 1 b=0 := by
    rw [show 1=Nat.succ 0 by rfl,shortcutOddCount_succ_mod]
    simp only [shortcutOddCount]; omega
  rw [ha] at h1
  omega

private theorem choose_hit {b d : ℕ} (hb : b ∈ addresses) :
    ∃ n, n ≡ b [MOD 2^53] ∧ n ≡ 3*d [MOD 9] ∧ Hit n := by
  obtain ⟨_,ho,h35,hf,hs⟩ := address hb
  obtain ⟨n,J,hn,hu,hm,h3,hj,hc,hsmall,ht⟩ :=
    MixedVisitRefinement.survivor53 ho (dvd_mul_right 3 d) hs hf
  have hn3 : 3 ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((h3.of_dvd (by decide : 3 ∣ 9)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 d)))
  refine ⟨n,hm,h3,hn,hu,hn3,?_,ht,⟨J,hj,hc⟩,hsmall⟩
  rintro ⟨v,hv⟩
  have hp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have he := shortcutOddCount_two_pow_mul_sub_one 35 hp
  rw [← hv,Nat.add_sub_cancel] at he
  have eq : n%2^35=b%2^35 := hm.of_dvd (pow_dvd_pow 2 (by decide : 35≤53))
  rw [← shortcutOddCount_mod_pow 35 n,eq,shortcutOddCount_mod_pow] at he
  omega

/-- Count pairs of prescribed binary and ternary addresses. Distinct
    pairs give different starts, without a global nonoverlap assumption. -/
private theorem triple (bs : Finset ℕ)
    (hbs : ∀ b ∈ bs, b<2^53)
    (ht : ∀ b ∈ bs, ∀ d : ℕ, ∃ n, n ≡ b [MOD 2^53] ∧ n ≡ 3*d [MOD 9] ∧ Hit n)
    (hcard : 710789149 ≤ bs.card) : ∃ S : Finset ℕ, 2132367447 ≤ S.card ∧ ∀ n ∈ S, Hit n := by
  classical
  let F := bs ×ˢ range 3
  have pick : ∀ p : ℕ × ℕ, ∃ n, p ∈ F →
      n ≡ p.1 [MOD 2^53] ∧ n ≡ 3*p.2 [MOD 9] ∧ Hit n := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨n,h⟩ := ht p.1 (mem_product.mp hp).1 p.2
      exact ⟨n,fun _ => h⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using pick
  refine ⟨F.image f,?_,?_⟩
  · have hinj : Set.InjOn f (↑F) := by
      intro p hp q hq he
      change p ∈ F at hp
      change q ∈ F at hq
      have h1 := (hf p hp).1
      have h2 := (hf p hp).2.1
      rw [he] at h1 h2
      have hb := h1.symm.trans (hf q hq).1
      have hc := h2.symm.trans (hf q hq).2.1
      have hp' := mem_product.mp hp
      have hq' := mem_product.mp hq
      apply Prod.ext
      · unfold Nat.ModEq at hb
        rwa [Nat.mod_eq_of_lt (hbs _ hp'.1),Nat.mod_eq_of_lt (hbs _ hq'.1)] at hb
      · have := mem_range.mp hp'.2
        have := mem_range.mp hq'.2
        unfold Nat.ModEq at hc
        omega
    rw [card_image_of_injOn hinj]
    unfold F
    rw [card_product,card_range]
    omega
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact (hf p hp).2.2

theorem many : ∃ S : Finset ℕ, 2132367447 ≤ S.card ∧ ∀ n ∈ S, Hit n :=
  triple addresses (fun _ h => (address h).1) (fun _ h _ => choose_hit h) lower_addresses

#print axioms many
end CollatzConjecture.MixedVisitTally
