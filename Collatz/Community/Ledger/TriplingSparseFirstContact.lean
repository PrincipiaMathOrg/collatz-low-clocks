import Collatz.Community.Ledger.TriplingSparseSignedPrefix
import Collatz.Community.Ledger.TriplingSparseFirstContactSeeds
import Collatz.Community.Ledger.TriplingSparseWitness

namespace CollatzConjecture.TriplingSparseSignedPrefix
open Function TriplingSparseInverseWords

theorem cast_step (n : ℕ) : step (n:ℤ)=(shortcutStep n:ℤ) := by
  simp only [step,shortcutStep,Nat.even_iff]
  split <;> split <;> omega

theorem cast_iter (s n : ℕ) : step^[s] (n:ℤ)=(shortcutStep^[s] n:ℤ) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [iterate_succ_apply',iterate_succ_apply' shortcutStep,ih,cast_step]

theorem odd_suffix_cancel (i : ℕ) (x t : ℤ)
    (e : evens (word i x)=0) (meet : 2^i*(step^[i] x+1)=6*t*3^i) : x=6*t-1 := by
  let w := word i x
  have length := word_length i x
  have split := length_sum (word i x)
  have no : odds (word i x)=i := by omega
  obtain ⟨hl,hu⟩ := signed_bounds (word i x)
  rw [e,pow_zero] at hl
  have origin : inverse (word i x) (-1) = -1 := le_antisymm hu hl
  have inv := displacement (word i x) ((step^[i] x:ℤ):ℚ) (-1)
  rw [no,length,undo,origin] at inv
  have mm : (2:ℚ)^i*((step^[i] x:ℤ)+1)=6*(t:ℚ)*3^i := by exact_mod_cast meet
  have eq : (3:ℚ)^i*((x:ℚ)+1)=(3:ℚ)^i*(6*t) := by linear_combination inv + mm
  have := mul_left_cancel₀ (show (3:ℚ)^i≠0 by positivity) eq
  exact_mod_cast (show (x:ℚ)=6*t-1 by linarith)

theorem signed_contact (H i g : ℕ) (gH : g ≤ H) (B c t y r : ℤ)
    (ht : 1024 ≤ t) (big : 2*2^H<t) (tr : t=17+3^(H+5)*r)
    (parent : 27*B=16*t-2)
    (allowed : 6*y ≤ B ∨ (c ≤ B ∧ c%9=1 ∧ (y=c ∨ y=9*c-1)))
    (meet : 2^i*(step^[g] y+1)=6*t*3^i) :
    c=B ∧ y=9*B-1 ∧ g=i+3 := by
  by_cases small : g ≤ i
  · have := short_contact g i H small gH t y (by omega) meet
    rcases allowed with h|⟨hc,_,h|h⟩ <;> omega
  let s := g-i
  have gs : g=s+i := by dsimp [s]; omega
  let x := step^[s] y
  have xi : step^[i] x=step^[g] y := by
    change step^[i] (step^[s] y)=_; rw [←iterate_add_apply]; congr 1; omega
  have mx : 2^i*(step^[i] x+1)=6*t*3^i := by rwa [xi]
  have oc : oddCount g y ≤ H := by
    have := length_sum (word g y); rw [word_length,word_odds] at this; omega
  obtain ⟨z,hz,cz⟩ := integral_correction H i (oddCount g y) oc r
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

end CollatzConjecture.TriplingSparseSignedPrefix


namespace CollatzConjecture.TriplingSparseObstruction
open Function TriplingSparseSignedPrefix TriplingSparseWitness

/-- Literal membership certificate for the OOR entry (615,576,1,1) of needed.py. -/
def oorWitness (B : ℕ) : Prop :=
  ∃ j : ℕ, B=154+144*j ∧
    shortcutStep^[2] (615+576*j)=9*B-1 ∧
    ∀ a ≤ (615+576*j).size, 615+576*j ≤ shortcutStep^[a] (615+576*j)

theorem sparse_first_contact (H : ℕ) :
    ∃ k : ℕ, let B := 10+144*k
             let v := shortcutStep^[3] (9*B-1)
             oorWitness B ∧
             (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B → shortcutStep^[i] v ≠ shortcutStep^[g] y) ∧
             (∀ c y i g : ℕ, 0<c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
               i ≤ H → g ≤ H → shortcutStep^[i] v=shortcutStep^[g] y →
               c=B ∧ y=9*B-1 ∧ g=i+3) := by
  let L := 4*H+100
  obtain ⟨r,div,lo,hi⟩ := crt H
  let k := 3^H*r
  let t := 17+3^(H+5)*r
  let B := 10+144*k
  change 2^L ∣ t at div
  change 2^L ≤ t at lo
  have ht : t=17+243*k := by dsimp [t,k]; rw [pow_add]; ring
  have p10 : 2^10 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  have pH : 2^(H+2) ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  rw [pow_add] at pH
  have hp : 0<(2:ℕ)^H := by positivity
  have large : 2*2^H<t := by omega
  have strong : 1024 ≤ t := by omega
  have hk : 1 ≤ k := by omega
  have hB : 27*B+2=16*t := by dsimp [B]; omega
  have hR : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast (rfl : t=17+3^(H+5)*r)
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := by
    have e := shortcutIterate_add_pow 3 89 (162*k)
    rw [show 9*B-1=89+2^3*(162*k) by dsimp [B]; omega,e,
        show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega
  have surv := survives H k t ht div hi
  have target (i g y : ℕ) (ih : i ≤ H)
      (meet : shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g] y) :
      (2:ℤ)^i*(step^[g] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    obtain ⟨u,eu⟩ := div
    have hL : i ≤ L := by dsimp [L]; omega
    have hu : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at eu; omega
    rw [early,show 6*t-1=2^L*(6*u)-1 by rw [eu]; ring_nf,
      tower_prefix _ _ _ hL (by omega)] at meet
    rw [cast_iter,←meet]
    have pos : 0<3^i*(2^(L-i)*(6*u)) := by positivity
    have eq : 2^i*(3^i*(2^(L-i)*(6*u))-1+1)=6*t*3^i := by
      rw [Nat.sub_add_cancel pos]
      calc
        _ = 6*(2^(i+(L-i))*u)*3^i := by rw [pow_add]; ring
        _ = _ := by rw [show i+(L-i)=L by omega,←eu]
    exact_mod_cast eq
  refine ⟨k,?_,?_,?_⟩
  · refine ⟨k-1,by omega,?_,?_⟩
    · have e := shortcutIterate_add_pow 2 39 (144*k)
      rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
        show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
    · rwa [show 615+576*(k-1)=39+576*k by omega]
  · intro y i g ih gh cheap meet
    have h := signed_contact H i g gh B 0 t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by exact_mod_cast (show (27*B:ℤ)=16*t-2 by omega))
      (Or.inl (by exact_mod_cast cheap)) (target i g y ih meet)
    dsimp [B] at h; omega
  · intro c y i g hc cb hr arm ih gh meet
    have hg : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by rcases arm with h|h <;> omega
    have h := signed_contact H i g gh B c t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) hR (by omega)
      (Or.inr ⟨by exact_mod_cast cb,by exact_mod_cast hr,hg⟩) (target i g y ih meet)
    omega

end CollatzConjecture.TriplingSparseObstruction
