import Collatz.Community.Ledger.ShiftedSourceWindow

/-!
A small two-sided adjustment of the visiting date can secure an actual
smaller visitor with strictly higher gain. For the last two branches
it matters that an inverse step can be inserted before the start.
-/
namespace CollatzConjecture.EightStepReplacement
open Function CommonContinuation ShiftedGapPower ExactArrival OptimalEndpoint
open ReciprocalGainTransfer ShiftedSourceWindow NearNeighborDescent
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

def Gap (n B : ℕ) : Prop :=
  n%128 = 127 ∧ (B = 28 ∨
    (B = 32 ∧ (n%9 = 1 ∨ n%9 = 3 ∨ n%9 = 7)) ∨
    (B = 48 ∧ n%256 = 255 ∧ n%9 = 3))

theorem at40 (v : ℕ) : shortcutStep^[8] (256*v+39) = 243*v+38 := by
  rw [show 256*v+39=2*(128*v+19)+1 by ring,iterate_succ_apply,odd,
    show 3*(128*v+19)+2=2*(192*v+29)+1 by ring,iterate_succ_apply,odd,
    show 3*(192*v+29)+2=2*(288*v+44)+1 by ring,iterate_succ_apply,odd,
    show 3*(288*v+44)+2=2*(432*v+67) by ring,iterate_succ_apply,even,
    show 432*v+67=16*(27*v+4)+3 by ring,four]
  ring

theorem adjust {n m j B : ℕ} (hn : 1024 ≤ n) (hc : Gap n B)
    (hm : n < m) (hu : m < n+B) (hj : 8 ≤ j) : Replace n m j 8 := by
  obtain ⟨hr,hb⟩ := hc
  have hpos : 0 < n := by omega
  by_cases h : m < n+28
  · obtain ⟨d,hd,hlt⟩ := ArbitraryClockTransfer.interval28 hr hm h
    exact from_drop hpos hm (by omega : d≤8) hj hlt
  by_cases he : m%2=0
  · apply from_drop hpos hm (by omega : 1≤8) hj
    rw [iterate_one,show m=2*(m/2) by omega,even]
    omega
  by_cases hf : m%4=1
  · apply from_drop hpos hm (by omega : 2≤8) hj
    rw [show m=4*(m/4)+1 by omega,two]
    omega
  have hd : m = n+28 ∨ m = n+32 ∨ m = n+36 ∨ m = n+40 ∨ m = n+44 := by omega
  rcases hd with h28|h32|h36|h40|h44
  · rcases (show m%3=2 ∨ m%9=4 by omega) with h3|h9
    · exact from_inverse (a:=1) (b:=0) (by omega) (by omega) (by norm_num; omega)
        (by norm_num; omega) (by norm_num) (by omega)
    · exact from_inverse (a:=2) (b:=1) (by omega) (by omega) (by norm_num; omega)
        (by norm_num; omega) (by norm_num) (by omega)
  · exact from_inverse (a:=1) (b:=0) (by omega) (by omega) (by norm_num; omega)
      (by norm_num; omega) (by norm_num) (by omega)
  · apply from_drop hpos hm (by omega : 4≤8) hj
    rw [show m=16*(m/16)+3 by omega,four]
    omega
  · apply from_drop hpos hm (by omega : 8≤8) hj
    rw [show m=256*(m/256)+39 by omega,at40]
    omega
  · apply from_drop hpos hm (by omega : 5≤8) hj
    rw [show m=32*(m/32)+11 by omega,five]
    omega

theorem replace_near {n m h j B : ℕ} (hn : 2^21 ≤ n) (hc : Gap n B)
    (hh : h ≤ 512) (hp : price h n ≤ (n:ℝ)+B+1)
    (hl : n ≤ m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    Replace n m j 8 := by
  have hb : B ≤ 48 := by unfold Gap at hc; omega
  have hp' : price h n < n*(1+1/25000:ℝ) := by
    linarith only [hp,show (B:ℝ) ≤ 48 by exact_mod_cast hb,
      show (2:ℝ)^21 ≤ n by exact_mod_cast hn]
  obtain ⟨hu,hj,hb,_⟩ := short (by omega) hl hh hp' he hg
  have hm' : m < n+B := by
    exact_mod_cast (show (m:ℝ) < n+B by linarith only [hb,hp])
  exact adjust (by omega) hc hu hm' (by omega)

theorem replace_long {n m h j B : ℕ} (hn : 2^43 ≤ n) (hc : Gap n B)
    (hh : h ≤ 34589489004) (hp : price h n ≤ (n:ℝ)+B+1)
    (hl : n ≤ m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    Replace n m j 8 := by
  have hb : B ≤ 48 := by unfold Gap at hc; omega
  have hp' : price h n < n*(1+LongClockLattice.eps) := by
    unfold LongClockLattice.eps
    linarith only [hp,show (B:ℝ) ≤ 48 by exact_mod_cast hb,
      show (2:ℝ)^43 ≤ n by exact_mod_cast hn]
  obtain ⟨hu,hj,hb,_⟩ := long (by omega) hl hh hp' he hg
  have hm' : m < n+B := by
    exact_mod_cast (show (m:ℝ) < n+B by linarith only [hb,hp])
  exact adjust (by omega) hc hu hm' (by omega)

/-- A direct construction. Neither visitor is required to be optimal.
The source may have dropped earlier or have a repeated value. -/
theorem transfer {n m h j B : ℕ} (hn : 2^21 ≤ n) (hc : Gap n B)
    (hh : h ≤ 512) (hp : price h n ≤ (n:ℝ)+B+1)
    (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    ∃ y k : ℕ, 0 < y ∧ y < n ∧ k ≤ j+8 ∧ j ≤ k+8 ∧
      shortcutStep^[h] n = shortcutStep^[k] y ∧ gain h n < gain k y := by
  exact project hm he hg (fun hl => replace_near hn hc hh hp hl he hg)

theorem transfer_long {n m h j B : ℕ} (hn : 2^43 ≤ n) (hc : Gap n B)
    (hh : h ≤ 34589489004) (hp : price h n ≤ (n:ℝ)+B+1)
    (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    ∃ y k : ℕ, 0 < y ∧ y < n ∧ k ≤ j+8 ∧ j ≤ k+8 ∧
      shortcutStep^[h] n = shortcutStep^[k] y ∧ gain h n < gain k y := by
  exact project hm he hg (fun hl => replace_long hn hc hh hp hl he hg)

theorem minimum {n m h j B : ℕ} (hn : 2^21 ≤ n) (hc : Gap n B)
    (hh : h ≤ 512) (hp : price h n ≤ (n:ℝ)+B+1)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) := by
  rcases lt_or_ge m n with hl|hl
  · exact Or.inl hl
  have hw' := hw j le_rfl n h (by omega) he.symm
  rcases eq_or_lt_of_le hw'.1 with ht|ht
  · have hmn := le_antisymm (hw'.2 ht.ge) hl
    subst m
    exact Or.inr ⟨rfl,(equal_date he ht).symm⟩
  obtain ⟨z,l,hz,_,_,_,hv',hg'⟩ := replace_near hn hc hh hp hl he ht
  exact False.elim (not_lt_of_ge (hw j le_rfl z l hz hv').1 hg')

theorem minimum_long {n m h j B : ℕ} (hn : 2^43 ≤ n) (hc : Gap n B)
    (hh : h ≤ 34589489004) (hp : price h n ≤ (n:ℝ)+B+1)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) := by
  rcases lt_or_ge m n with hl|hl
  · exact Or.inl hl
  have hw' := hw j le_rfl n h (by omega) he.symm
  rcases eq_or_lt_of_le hw'.1 with ht|ht
  · have hmn := le_antisymm (hw'.2 ht.ge) hl
    subst m
    exact Or.inr ⟨rfl,(equal_date he ht).symm⟩
  obtain ⟨z,l,hz,_,_,_,hv',hg'⟩ := replace_long hn hc hh hp hl he ht
  exact False.elim (not_lt_of_ge (hw j le_rfl z l hz hv').1 hg')

#print axioms at40
#print axioms adjust
#print axioms transfer
#print axioms transfer_long
#print axioms minimum
#print axioms minimum_long
end
end CollatzConjecture.EightStepReplacement
