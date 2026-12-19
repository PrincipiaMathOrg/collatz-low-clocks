import Collatz.Community.Ledger.TriplingMersennePostSynchronization
import Collatz.Community.Ledger.TriplingMersenneAdditiveCore

/-! Crossings between a stable pre-center value and a post-center value
are excluded when their powers of three absorb the post-center horizon. -/
namespace CollatzConjecture.TriplingMersenneMixedBucket

open TriplingMersenneCenters TriplingMersennePostSynchronization
open private ordered from Collatz.Community.Ledger.TriplingMersennePostSynchronization

/-- A short trajectory from an odd multiple of X minus one cannot hit an
even multiple of X minus one. X need only cover the power of three at p. -/
theorem no_short_even_hit {m n A B X p : ℕ} (hm : m+1=A*X) (hn : n+1=B*X)
    (oa : Odd A) (eb : Even B) (width : 3^p ≤ X) : shortcutStep^[p] m ≠ n := by
  intro meet
  have ⟨clock,coeff⟩ := ordered hm hn oa (q:=0) (Nat.zero_le p) width
    (by simpa only [Function.iterate_zero_apply] using meet)
  subst p
  simp only [shortcutSlope, Nat.mul_one] at coeff
  rw [coeff] at oa
  exact (Nat.not_even_iff_odd.mpr oa) eb

/-- One trajectory starts at an odd multiple of 3^a minus one, and the
other value is 2^d*3^b−1 with positive binary exponent. -/
theorem no_pre_cross {m n A a b d p : ℕ} (hm : m+1=A*3^a)
    (hn : n+1=2^d*3^b) (oa : Odd A) (hd : 0 < d)
    (ha : p ≤ a) (hb : p ≤ b) : shortcutStep^[p] m ≠ n := by
  have factor (e : ℕ) (he : p ≤ e) : (3:ℕ)^e=3^(e-p)*3^p := by
    conv_lhs => rw [show e=(e-p)+p by omega, pow_add]
  apply no_short_even_hit (A:=A*3^(a-p)) (B:=2^d*3^(b-p)) (X:=3^p)
  · rw [hm, factor a ha]
    ring
  · rw [hn, factor b hb]
    ring
  · exact oa.mul ((show Odd (3:ℕ) by decide).pow)
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    refine ⟨2^r*3^(b-p),?_⟩
    rw [pow_succ]
    ring
  · exact le_rfl

theorem left_post_right_pre {J u p g : ℕ} (hj : 8 ≤ J) (eqn : 3*u+17=2^(J+4))
    (glo : 12 ≤ g) (gu : g < J+4) (pay : p ≤ g-7) (cap : p ≤ J-3) :
    shortcutStep^[J+4+p] u ≠ shortcutStep^[g] (81*u) := by
  rw [Nat.add_comm (J+4) p, Function.iterate_add_apply]
  have hcenter := (center_pair hj eqn).1
  have pos : 0 < (3:ℕ)^(J-3) := by positivity
  apply no_pre_cross (A:=27) (a:=J-3) (b:=g-7) (d:=J+4-g)
    (by omega) (right_prefix eqn glo gu.le) (by decide) (by omega) cap pay

theorem left_pre_right_post {J u p i : ℕ} (hj : 8 ≤ J) (eqn : 3*u+17=2^(J+4))
    (ilo : 4 ≤ i) (iu : i < J+4) (pay : p ≤ i-4) (cap : p ≤ J-3) :
    shortcutStep^[i] u ≠ shortcutStep^[J+4+p] (81*u) := by
  rw [Nat.add_comm (J+4) p, Function.iterate_add_apply]
  have hcenter := (center_pair hj eqn).2
  have pos : 0 < (3:ℕ)^(J-3) := by positivity
  exact Ne.symm (no_pre_cross (A:=1) (a:=J-3) (b:=i-4) (d:=J+4-i)
    (by simpa only [one_mul] using (show shortcutStep^[J+4] (81*u)+1=3^(J-3) by omega))
    (left_prefix eqn ilo iu.le) (by decide) (by omega) cap pay)

#print axioms left_post_right_pre
#print axioms left_pre_right_post
end CollatzConjecture.TriplingMersenneMixedBucket

/-! Size separation for mixed clock pairs in a window proportional to J. -/
namespace CollatzConjecture.TriplingMersenneWindowSize
open TriplingMersenneEarlyLate

private theorem ternary_gap {J L : ℕ} (large : 4*L+112 ≤ J) :
    (2:ℕ)^(J+2*L+27) ≤ 3^(J-3) := by
  let t := (J-3)/2
  have he : J+2*L+27 ≤ 3*t := by dsimp [t]; omega
  have ht : 2*t ≤ J-3 := by dsimp [t]; omega
  calc (2:ℕ)^(J+2*L+27) ≤ 2^(3*t) := Nat.pow_le_pow_right (by decide) he
       _ = 8^t := by rw [pow_mul]; norm_num
       _ ≤ 9^t := Nat.pow_le_pow_left (by decide) t
       _ = 3^(2*t) := by rw [pow_mul]; norm_num
       _ ≤ 3^(J-3) := Nat.pow_le_pow_right (by decide) ht

/-- A pre-center clock at most twelve past the tail delay is strictly smaller
than either post-center orbit at that delay, for either possible start. -/
theorem early_lt_tail {J L u n m i d : ℕ} (large : 4*L+112 ≤ J)
    (start : 3*u+17=2^(J+4)) (small : n ≤ 81*u) (lower : 3^(J-3)-1 ≤ m)
    (hi : i ≤ d+12) (hd : d ≤ L) : shortcutStep^[i] n < shortcutStep^[d] m := by
  have hu : u ≤ 2^(J+4) := by omega
  have hi' : (2:ℕ)^i ≤ 2^(d+12) := Nat.pow_le_pow_right (by decide) hi
  have hd' : (2:ℕ)^d ≤ 2^L := Nat.pow_le_pow_right (by decide) hd
  have di : (2:ℕ)^(d+12) ≤ 2^(L+12) := Nat.pow_le_pow_right (by decide) (by omega)
  have early : shortcutStep^[i] n ≤ 2^(J+L+23) := calc
    shortcutStep^[i] n ≤ 2^i*n := (iter_bounds n i).1
    _ ≤ 2^(L+12)*(81*2^(J+4)) := Nat.mul_le_mul (hi'.trans di) (small.trans (Nat.mul_le_mul_left 81 hu))
    _ ≤ 2^(L+12)*(2^7*2^(J+4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 81 ≤ 2^7))
    _ = 2^(J+L+23) := by rw [←pow_add, ←pow_add]; congr 1; omega
  have late := (iter_bounds m d).2
  have gap := ternary_gap large
  by_contra! he
  have ub : 2^d * shortcutStep^[d] m ≤ 2^(J+2*L+23) := calc
    2^d*shortcutStep^[d] m ≤ 2^L*2^(J+L+23) := Nat.mul_le_mul hd' (he.trans early)
    _ = 2^(J+2*L+23) := by rw [←pow_add]; congr 1; omega
  have leap : (2:ℕ)^(J+2*L+27) = 2^(J+2*L+23)*16 := by
    rw [show J+2*L+27=J+2*L+23+4 by omega,pow_add]; norm_num
  have pos : 0 < (2:ℕ)^(J+2*L+23) := by positivity
  omega

#print axioms early_lt_tail
end CollatzConjecture.TriplingMersenneWindowSize

namespace CollatzConjecture.TriplingMersenneCompleteWindow
open TriplingMersenneMixedBucket TriplingMersenneWindowSize TriplingMersenneCenters

/-- In this window every meeting of the full two histories has equal clocks,
and those clocks are at or past the ternary center. -/
theorem locate {J L u i g : ℕ} (hj : 128 ≤ J) (window : 4*L+112 ≤ J)
    (start : 3*u+17=2^(J+4)) (hi : i ≤ J+4+L) (hg : g ≤ J+4+L)
    (meet : shortcutStep^[i] u = shortcutStep^[g] (81*u)) : J+4 ≤ i ∧ i=g := by
  have pc := center_pair (by omega) start
  have lc (d : ℕ) : shortcutStep^[J+4+d] u = shortcutStep^[d] (27*3^(J-3)-1) := by
    rw [Nat.add_comm (J+4) d, Function.iterate_add_apply, pc.1]
  have rc (d : ℕ) : shortcutStep^[J+4+d] (81*u) = shortcutStep^[d] (3^(J-3)-1) := by
    rw [Nat.add_comm (J+4) d, Function.iterate_add_apply, pc.2]
  by_cases il : i < J+4
  · exfalso
    by_cases gl : g < J+4
    · exact pre_separated hj start il.le gl.le meet
    · let d := g-(J+4)
      have de : g=J+4+d := by dsimp [d]; omega
      have hd : d ≤ L := by dsimp [d]; omega
      rw [de] at meet
      by_cases early : i ≤ d+12
      · rw [rc] at meet
        exact (early_lt_tail window start (by omega) le_rfl early hd).ne meet
      · exact left_pre_right_post (by omega) start (by omega) il (by omega) (by omega) meet
  · let d := i-(J+4)
    have di : i=J+4+d := by dsimp [d]; omega
    have hd : d ≤ L := by dsimp [d]; omega
    have hl : J+4 ≤ i := by omega
    refine ⟨hl,?_⟩
    rw [di] at meet
    by_cases gl : g < J+4
    · exfalso
      by_cases early : g ≤ d+12
      · rw [lc] at meet
        exact (early_lt_tail window start (le_refl (81*u))
          (by omega : 3^(J-3)-1 ≤ 27*3^(J-3)-1) early hd).ne' meet
      · exact left_post_right_pre (by omega) start (by omega) gl (by omega) (by omega) meet
    · let e := g-(J+4)
      have ge : g=J+4+e := by dsimp [e]; omega
      have he : e ≤ L := by dsimp [e]; omega
      rw [ge,lc,rc] at meet
      have same := (TriplingMersennePostSynchronization.post_center (by omega : max d e ≤ J-3) meet).1
      omega

/-- One synchronized endpoint comparison decides existence of any meeting in
both original histories through the whole window. -/
theorem meeting_iff_terminal {J L u : ℕ} (hj : 128 ≤ J) (window : 4*L+112 ≤ J)
    (start : 3*u+17=2^(J+4)) :
    (∃ i ≤ J+4+L, ∃ g ≤ J+4+L, shortcutStep^[i] u = shortcutStep^[g] (81*u)) ↔
    shortcutStep^[L] (27*3^(J-3)-1) = shortcutStep^[L] (3^(J-3)-1) := by
  have pc := center_pair (by omega) start
  have reduce : (shortcutStep^[J+4+L] u = shortcutStep^[J+4+L] (81*u)) ↔
      shortcutStep^[L] (27*3^(J-3)-1) = shortcutStep^[L] (3^(J-3)-1) := by
    rw [Nat.add_comm (J+4) L, Function.iterate_add_apply shortcutStep L (J+4) u,
      Function.iterate_add_apply shortcutStep L (J+4) (81*u), pc.1, pc.2]
  refine Iff.trans ?_ reduce
  constructor
  · rintro ⟨i,hi,g,hg,meet⟩
    obtain ⟨_,rfl⟩ := locate hj window start hi hg meet
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd,Nat.add_comm i d,Function.iterate_add_apply,Function.iterate_add_apply,meet]
  · exact fun h => ⟨_,le_rfl,_,le_rfl,h⟩

/-- All index classes at every census depth through 32 satisfy the full-history bound. -/
theorem paper_window (j L : ℕ) (depth : L ≤ 32) :
    let J := TriplingMersenneArithmetic.exponent j
    let u := 5+72*TriplingMersenneArithmetic.parentIndex j
    (∃ i ≤ J+4+L, ∃ g ≤ J+4+L, shortcutStep^[i] u = shortcutStep^[g] (81*u)) ↔
      shortcutStep^[L] (27*3^(J-3)-1) = shortcutStep^[L] (3^(J-3)-1) := by
  dsimp only
  apply meeting_iff_terminal _ _ (TriplingMersenneArithmetic.start_eq j)
  · unfold TriplingMersenneArithmetic.exponent; omega
  · unfold TriplingMersenneArithmetic.exponent; omega

#print axioms paper_window
#print axioms locate
#print axioms meeting_iff_terminal
end CollatzConjecture.TriplingMersenneCompleteWindow
