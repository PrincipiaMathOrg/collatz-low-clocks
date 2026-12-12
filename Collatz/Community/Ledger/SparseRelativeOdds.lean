import Collatz.Community.Ledger.TriplingSparseFirstContact
namespace CollatzConjecture.SparseRelativeOdds
open Function TriplingSparseSignedPrefix TriplingSparseInverseWords
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

theorem relative (H i o : ℕ) (sm : o≤H+i+2) (r : ℤ) :
    ∃ z : ℤ, 81∣z ∧ 3^o*z=6*(17-(17+3^(H+5)*r))*3^i := by
  let a:=H+i+2-o
  have eq : H+5+i+1=o+(4+a) := by unfold a;omega
  refine ⟨-(2*3^(4+a)*r),⟨-(2*3^a*r),by rw [pow_add];ring⟩,?_⟩
  calc
    _ = -(2*(3:ℤ)^(o+(4+a))*r) := by rw [pow_add];ring
    _ = _ := by rw [←eq,pow_succ,pow_add];ring

theorem growth (g : ℕ) {y : ℤ} (pos : 0<y) :
    2^g*(step^[g] y+1) ≤ 3^g*(y+1) := by
  induction g generalizing y with
  | zero => simp
  | succ g ih =>
    have p : 0<step y ∧ 2*(step y+1) ≤ 3*(y+1) := by unfold step;split <;> omega
    rw [iterate_succ_apply,pow_succ',pow_succ]
    calc
      _ = 2*(2^g*(step^[g] (step y)+1)) := by ring
      _ ≤ 2*(3^g*(step y+1)) := mul_le_mul_of_nonneg_left (ih p.1) (by decide)
      _ = 3^g*(2*(step y+1)) := by ring
      _ ≤ 3^g*(3*(y+1)) := mul_le_mul_of_nonneg_left p.2 (by positivity)
      _ = _ := by ring

theorem delay {g i : ℕ} {t y : ℤ} (pos : 0<y) (sm : y+1<6*t)
    (meet : 2^i*(step^[g] y+1)=6*t*3^i) : i<g := by
  by_contra! l
  have c : (2:ℤ)^(i-g) ≤ 3^(i-g) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have bad : 2^i*(step^[g] y+1) < 6*t*3^i := by
    calc
      _ = 2^(i-g)*(2^g*(step^[g] y+1)) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel l]
      _ ≤ 2^(i-g)*(3^g*(y+1)) := mul_le_mul_of_nonneg_left (growth _ pos) (by positivity)
      _ ≤ 3^(i-g)*(3^g*(y+1)) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = 3^i*(y+1) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel l]
      _ < 3^i*(6*t) := (mul_lt_mul_of_pos_left sm (by positivity))
      _ = _ := by ring
  exact bad.ne meet

/-- Relative-budget variant of TriplingSparseSignedPrefix.signed_contact.
    The seed identification below follows that ledger proof. -/
theorem contact (H i g : ℕ) (B c t y r : ℤ)
    (ht : 1024≤t) (pos : 0<y) (tr : t=17+3^(H+5)*r)
    (parent : 27*B=16*t-2) (sm : oddCount g y≤H+i+2)
    (allowed : 6*y ≤ B ∨ (c ≤ B ∧ c%9=1 ∧ (y=c ∨ y=9*c-1)))
    (meet : 2^i*(step^[g] y+1)=6*t*3^i) :
    c=B ∧ y=9*B-1 ∧ g=i+3 := by
  have late:=delay (t:=t) pos (by rcases allowed with h|⟨hc,_,h|h⟩ <;> omega) meet
  let s := g-i
  have gs : g=s+i := by dsimp [s]; omega
  let x := step^[s] y
  have xi : step^[i] x=step^[g] y := by
    change step^[i] (step^[s] y)=_; rw [←iterate_add_apply]; congr 1; omega
  have mx : 2^i*(step^[i] x+1)=6*t*3^i := by rwa [xi]
  obtain ⟨z,hz,cz⟩ := relative H i (oddCount g y) sm r
  rw [←tr] at cz
  let Y := y+2^s*z
  have rep := seed_representation i s y z t x rfl mx (by rwa [gs,word_add_odds] at cz)
  have seed := suffix_seed _ _ rep
  have pos : 0<Y := positive_of_iter_positive seed.1
  have bound := seed_upper i s y z t (by omega) (by rwa [←gs]) (by rwa [←gs])
  have cong : 81 ∣ Y-y := by
    obtain ⟨k,hk⟩ := hz; refine ⟨2^s*k,?_⟩; dsimp [Y]; rw [hk]; ring
  rcases allowed with tiny|⟨hc,hr,arm⟩
  · exact (tiny_terminal_excluded t y Y B ht parent tiny pos bound).elim
  have arms := physical_seeds B c t y Y ht parent hc hr arm pos cong bound
  have values : Y.toNat=1 ∨ Y.toNat=8 ∨ Y.toNat=89 := by rcases arms with ⟨_,h⟩|⟨_,h|h⟩ <;> omega
  obtain ⟨cap,unique⟩ := TriplingSparseFirstContactSeeds.census _ s values
  have ci : step^[s] Y=(shortcutStep^[s] Y.toNat:ℤ) := by
    convert cast_iter s Y.toNat using 2; omega
  obtain ⟨e,hit⟩ := seed.2 (by rw [ci]; exact_mod_cast cap)
  rw [ci] at hit
  obtain ⟨v89,s3⟩ := unique (by exact_mod_cast hit)
  have y89 : Y=89 := by omega
  have xval := odd_suffix_cancel i x t e mx
  have orig : y=89+2^3*(-z) := by change y+2^s*z=89 at y89; rw [s3] at y89; omega
  have three : x=101+9*(-z) := by
    change step^[s] y=_
    rw [s3,orig,shift]
    rfl
  rcases arms with ⟨_,h⟩|⟨hy,_⟩ <;> omega

#print axioms contact
end CollatzConjecture.SparseRelativeOdds
