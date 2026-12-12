import Collatz.Community.Ledger.PaidTowerFixedPoint

/-! A stronger whole-grade shadow bound and its shared physical-window consumer.
The original window cutoff and covered recovery are retained. This does not
assert that the unaligned remainder, a whole Three row, or Collatz is solved. -/
namespace CollatzConjecture.PaidTowerFirstEdgeDepth
open Function PhysicalBinaryWindow PhysicalBinaryRank FixedPointTowerShadow


private theorem scale_even (r : ℕ) : 3^(5*r+15) ≤ 2^(8*r+24) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    calc
      3^(5*(r+1)+15) = 3^(5*r+15)*243 := by
        rw [show 5*(r+1)+15=(5*r+15)+5 by omega,pow_add]
        norm_num
      _ ≤ 2^(8*r+24)*256 := Nat.mul_le_mul ih (by decide)
      _ = 2^(8*(r+1)+24) := by
        rw [show 8*(r+1)+24=(8*r+24)+8 by omega,pow_add 2 (8*r+24) 8]
        norm_num

private theorem scale_odd (r : ℕ) : 3^(5*r+17) ≤ 2^(8*r+27) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    calc
      3^(5*(r+1)+17) = 3^(5*r+17)*243 := by
        rw [show 5*(r+1)+17=(5*r+17)+5 by omega,pow_add]
        norm_num
      _ ≤ 2^(8*r+27)*256 := Nat.mul_le_mul ih (by decide)
      _ = 2^(8*(r+1)+27) := by
        rw [show 8*(r+1)+27=(8*r+27)+8 by omega,pow_add 2 (8*r+27) 8]
        norm_num

private theorem scale_limit (s : ℕ) :
    3^((s+s/2+12)+1)*3^(s+2) ≤ 4^(s+s/2+12)*2^s := by
  have parity : s=2*(s/2) ∨ s=2*(s/2)+1 := by omega
  rcases parity with hs | hs
  · have hn : s+s/2+12=3*(s/2)+12 := by omega
    rw [hn,←pow_add,show (3*(s/2)+12)+1+(s+2)=5*(s/2)+15 by omega]
    have eq : (4:ℕ)^(3*(s/2)+12)*2^s=2^(8*(s/2)+24) := by
      rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_add]
      congr 1
      omega
    rw [eq]
    exact scale_even (s/2)
  · have hn : s+s/2+12=3*(s/2)+13 := by omega
    rw [hn,←pow_add,show (3*(s/2)+13)+1+(s+2)=5*(s/2)+17 by omega]
    have eq : (4:ℕ)^(3*(s/2)+13)*2^s=2^(8*(s/2)+27) := by
      rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_add]
      congr 1
      omega
    rw [eq]
    exact scale_odd (s/2)

private theorem scale_depth {s h : ℕ} (deep : s+s/2+12 ≤ h) :
    3^(h+1)*3^(s+2) ≤ 4^h*2^s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le deep
  calc
    3^((s+s/2+12+j)+1)*3^(s+2) =
        (3^((s+s/2+12)+1)*3^(s+2))*3^j := by
      rw [show (s+s/2+12+j)+1=((s+s/2+12)+1)+j by omega,pow_add]
      ring
    _ ≤ (4^(s+s/2+12)*2^s)*3^j := Nat.mul_le_mul_right _ (scale_limit s)
    _ ≤ (4^(s+s/2+12)*2^s)*4^j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
    _ = 4^(s+s/2+12+j)*2^s := by rw [pow_add];ring


private theorem labels_fit {s w h a : ℕ} (deep : s+s/2+12≤h)
    (crest : 3^(s+2)*w=1+4^h*a) :
    0<a ∧ 8*(a+1)<9*(2^s*w) ∧ 8*((2+3^(h+1)*a)+1)<9*(2^s*w) := by
  have ap : 0<a := by
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at crest
  have exp_lt : 3^(h+1)*a < 2^s*w := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4^h)
    calc
      4^h*(3^(h+1)*a) = 3^(h+1)*(4^h*a) := by ring
      _ < 3^(h+1)*(3^(s+2)*w) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = (3^(h+1)*3^(s+2))*w := by ring
      _ ≤ (4^h*2^s)*w := Nat.mul_le_mul_right _ (scale_depth deep)
      _ = 4^h*(2^s*w) := by ring
  have room : 24 ≤ 3^(h+1)*a := by
    have p : 27 ≤ 3^(h+1) := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 3≤h+1)
    have q : 3^(h+1) ≤ 3^(h+1)*a := Nat.le_mul_of_pos_right _ ap
    omega
  have le : a ≤ 3^(h+1)*a := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨ap, by omega, by omega⟩

/-- A least failing binary edge cannot come from a crest divisible by this
many powers of four. The price comparison uses every smaller edge, not
a sparse or heuristic stopping-time test. -/
private theorem first_edge_shadow_bound {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w h a : ℕ} (first : PhysicalBinaryRank.FirstEdge P (2^s*w))
    (crest : 3^(s+2)*w=1+4^h*a) : h<s+s/2+12 := by
  obtain ⟨pos, fail, smaller⟩ := first
  have wp : 0<w := by
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at pos
  by_contra! deep
  obtain ⟨ap, lo, hi⟩ := labels_fit deep crest
  have label (n : ℕ) (np : 0<n) (fee : 8*(n+1)<9*(2^s*w)) : P n ↔ P 1 :=
    PhysicalBinaryWindow.labels_through hp n
      (fun z zp pay => smaller z zp (by omega)) n np le_rfl
  exact fail ((PhysicalBinaryRank.edge_iff_tower hp wp rfl).mpr
    ((tower_iff hp crest).mpr ((label a ap lo).trans ((label _ (by omega) hi).symm))))

/-- The first-edge bound expressed without choosing an exact valuation. -/
theorem first_edge_shadow_not_dvd {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (first : PhysicalBinaryRank.FirstEdge P (2^s*w)) :
    ¬ 4^(s+s/2+12) ∣ (3^(s+2)*w-1) := by
  rintro ⟨a, ha⟩
  have wp : 0<w := by
    by_contra! bad
    have up := first.1
    simp [Nat.eq_zero_of_le_zero bad] at up
  have cp : 0<3^(s+2)*w := Nat.mul_pos (by positivity) wp
  have lt := first_edge_shadow_bound hp first (h:=s+s/2+12) (a:=a) (by omega)
  exact (Nat.lt_irrefl _) lt


/-- Omit all sufficiently aligned inner queries at the unchanged physical window. -/
theorem window_of_unaligned_units {P : ℕ → Prop}
    (hp : ∀n : ℕ, P n ↔ P (shortcutStep n))
    {d cap : ℕ} {covered : ℕ → Prop}
    (recover : ∀u : ℕ, 0<u → d*u≤cap → covered u →
      SparseBinaryDiagonal.Earlier P u → Edge P u)
    (test : ∀s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 →
      d*(2^s*w)≤cap → ¬covered (2^s*w) →
      ¬4^(s+s/2+12) ∣ (3^(s+2)*w-1) → Tower P s w) :
    Window P d cap := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro pu fee
    have small : SparseBinaryDiagonal.Earlier P u := fun z zp zu =>
      ih z zu zp ((Nat.mul_le_mul_left d zu.le).trans fee)
    by_contra fail
    by_cases settled : covered u
    · exact fail (recover u pu fee settled small)
    have first : FirstEdge P u := ⟨pu,fail,small⟩
    obtain ⟨_,s,w,form,ow,wu,near,bad⟩ := first_edge_canonical hp first
    have at_form : FirstEdge P (2^s*w) := by simpa only [form] using first
    have shallow := first_edge_shadow_not_dvd hp at_form
    exact bad (test s w ow wu near (by rwa [←form]) (by rwa [←form]) shallow)

#print axioms first_edge_shadow_not_dvd
#print axioms window_of_unaligned_units
end CollatzConjecture.PaidTowerFirstEdgeDepth
