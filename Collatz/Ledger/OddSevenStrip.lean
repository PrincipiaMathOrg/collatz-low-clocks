import Collatz.Ledger.OddSevenTable

/-! # Realization of the finite comparison by rational errors -/

namespace CollatzConjecture.OddSeven

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def gap (m : ℤ) (y x : ℕ) : ℚ := (y:ℚ) - (2:ℚ)^m * x

def Strip (m : ℤ) (d t : ℚ) : Prop :=
  (2:ℚ)^m - d < t ∧
  ((m < 0 ∧ d < 2*t) ∨ (∃ b l : ℤ, (m,b,l) ∈ rows ∧ d = b ∧ (l:ℚ) < 64*t))

theorem Strip.init {y : ℕ} {t : ℚ} (ht : 1 < t) : Strip 0 (gap 0 y y) t := by
  have h : gap 0 y y = 0 := by simp [gap]
  rw [h]
  refine ⟨by simpa, Or.inr ⟨0,64,by decide +kernel,by simp,?_⟩⟩
  norm_num
  linarith

theorem Strip.cap {m : ℤ} {d t : ℚ} (s : Strip m d t) : m ≤ 4 := by
  rcases s.2 with ⟨h,_⟩ | ⟨b,l,h,_,_⟩
  · omega
  · exact (row_bounds h).2.1

theorem gap_step {m : ℤ} {e p y x Y X : ℕ}
    (hy : 3*Y+1 = 2^e*y) (hx : 3*X+1 = 2^p*x) :
    3 * gap (m+e-p) Y X = (2:ℚ)^e * gap m y x + (2:ℚ)^(m+(e:ℤ)-p) - 1 := by
  have a : 3*(Y:ℚ)+1 = (2:ℚ)^e*y := by exact_mod_cast hy
  have b : 3*(X:ℚ)+1 = (2:ℚ)^p*x := by exact_mod_cast hx
  have c : (2:ℚ)^(m+(e:ℤ)-p) * (2:ℚ)^p = (2:ℚ)^m * (2:ℚ)^e := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ)≠0), sub_add_cancel,
        zpow_add₀ (by norm_num : (2:ℚ)≠0), zpow_natCast]
  unfold gap
  linear_combination a - (2:ℚ)^(m+(e:ℤ)-p) * b - (x:ℚ) * c

theorem gap_congr {j : ℕ} {y x : ℕ} (hy : Odd y) (hx : Odd x) :
    ∃ b : ℤ, gap j y x = b ∧ b%2 = (if j=0 then 0 else 1) := by
  refine ⟨(y:ℤ)-2^j*x,?_,?_⟩
  · simp [gap]
  · have a := Nat.odd_iff.mp hy
    have b := Nat.odd_iff.mp hx
    cases j with
    | zero => simp; omega
    | succ k =>
      rw [pow_succ]
      have h : (2:ℤ)^k * 2 * x = 2*(2^k*(x:ℤ)) := by ring
      rw [h, if_neg (Nat.succ_ne_zero _)]
      omega

theorem gap_negative {m : ℤ} {y x : ℕ} (hm : -3 ≤ m) (hn : m < 0)
    (hx : Odd x) :
    ∃ q : ℤ, (q:ℚ) = 8*gap m y x ∧
      ((m = -1 ∧ q%8=4) ∨ (m = -2 ∧ q%4=2) ∨ (m = -3 ∧ q%2=1)) := by
  have h := Nat.odd_iff.mp hx
  rcases show m= -1 ∨ m= -2 ∨ m= -3 by omega with rfl | rfl | rfl
  · exact ⟨8*y-4*(x:ℤ), by norm_num [gap]; ring, by omega⟩
  · exact ⟨8*y-2*(x:ℤ), by norm_num [gap]; ring, by omega⟩
  · exact ⟨8*y-(x:ℤ), by norm_num [gap]; ring, by omega⟩

theorem Strip.encode {m : ℤ} {y x : ℕ} {t : ℚ}
    (s : Strip m (gap m y x) t) (h : -3 ≤ m) (hx : Odd x)
    (lo : 1 < t) (hi : t < 7) :
    ∃ q l : ℤ, entry m q l ∧ (q:ℚ) = 8*gap m y x ∧ (l:ℚ)<64*t := by
  rcases s.2 with ⟨hm,hd⟩ | ⟨b,l,hb,db,ll⟩
  · obtain ⟨q,hq,con⟩ := gap_negative (y:=y) h hm hx
    have pos : 0 < (2:ℚ)^m := by positivity
    have h₁ : (-56:ℚ) < q := by linarith [s.1]
    have h₂ : (q:ℚ) < 112 := by linarith
    have a : -56 < q := by exact_mod_cast h₁
    have b : q < 112 := by exact_mod_cast h₂
    refine ⟨q,max 64 (4*q),Or.inr ⟨by omega,by omega,con,rfl⟩,hq,?_⟩
    rcases max_choice (64:ℤ) (4*q) with c | c <;> rw [c] <;> push_cast <;> linarith
  · exact ⟨8*b,l,Or.inl ⟨b,hb,rfl⟩,by rw [db]; push_cast; ring,ll⟩

theorem outward_residue {j d : ℤ} {Y X e : ℕ} (hj : j < 0)
    (a : 3 * gap j Y X = (2:ℚ)^e * d + (2:ℚ)^j - 1) :
    ((2:ℤ)^e*d-1)%3 ≠ 0 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j = -(k:ℤ) := ⟨(-j).toNat,by omega⟩
  rw [hk] at a
  unfold gap at a
  rw [zpow_neg, zpow_natCast] at a
  have z : 3*((2:ℚ)^k*Y-X) = (2:ℚ)^k*(2^e*d-1)+1 := by
    field_simp at a
    linarith
  have v : 3*((2:ℤ)^k*Y-X) = (2:ℤ)^k*(2^e*d-1)+1 := by exact_mod_cast z
  intro neg
  obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero neg
  rw [hw] at v
  have eq : (2:ℤ)^k * (3*w) = 3*(2^k*w) := by ring
  rw [eq] at v
  omega

#print axioms gap_step
#print axioms Strip.encode
#print axioms outward_residue

end CollatzConjecture.OddSeven
