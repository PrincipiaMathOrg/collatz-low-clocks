import Collatz.Community.Ledger.B09BranchJoin
namespace CollatzConjecture.B09ThreeTails
open AdjacentSmoothTransport B09BottomDescent B09BranchJoin
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000

def exceptions : Tree → ℕ → ℕ → List (ℕ × ℕ)
  | .leaf _, _,_ => []
  | .skip, a,d => [(a,d)]
  | .fork l r, a,d => exceptions l a (2*d) ++ exceptions r (a+d) (2*d)

theorem miss {T : Tree} {a d t : ℕ} (h : accepts T t≠true) :
    ∃ p ∈ exceptions T a d, ∃ i : ℕ, a+d*t=p.1+p.2*i := by
  induction T generalizing a d t with
  | leaf => exact (h rfl).elim
  | skip => exact ⟨(a,d),by simp [exceptions],t,rfl⟩
  | fork l r il ir =>
    simp only [accepts] at h
    split at h
    · obtain ⟨p,mem,i,e⟩ := il (a:=a) (d:=2*d) h
      refine ⟨p,List.mem_append_left _ mem,i,?_⟩
      rw [←e,show a+d*t=a+2*d*(t/2) by
        calc
          _ = a+d*(2*(t/2)) := by congr 2;omega
          _ = _ := by ring]
    · obtain ⟨p,mem,i,e⟩ := ir (a:=a+d) (d:=2*d) h
      refine ⟨p,List.mem_append_right _ mem,i,?_⟩
      rw [←e,show a+d*t=a+d+2*d*(t/2) by
        calc
          _ = a+d*(1+2*(t/2)) := by congr 2;omega
          _ = _ := by ring]


theorem check36 : (exceptions case36 55 64).all (fun p =>
    decide ((3*(48341+59049*p.1)+20)%16777216=0 ∧ p.2%16777216=0))=true := by
  decide +kernel

theorem tail36 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j : ℕ} (paid : Paid P (b9 j)) (res : (48341+59049*j)%64=36)
    (fail : ¬ Q P (b9 j)) : 16777216 ∣ 3*(48341+59049*j)+20 := by
  have e : j%64=55 := by
    have v := Nat.mod_add_div (48341+59049*j) 64
    rw [res] at v
    have u : j=55+64*(25*((48341+59049*j)/64)-(23066*j+18870)) := by omega
    omega
  have h : accepts case36 (j/64)≠true := fun hit => fail (branch36 inv paid res hit)
  obtain ⟨p,mem,i,z⟩ := miss (a:=55) (d:=64) h
  have ad := List.all_eq_true.mp check36 _ mem
  simp only [decide_eq_true_eq] at ad
  rw [←e,Nat.mod_add_div] at z
  rw [z,show 3*(48341+59049*(p.1+p.2*i))+20 =
    (3*(48341+59049*p.1)+20)+p.2*(3*59049*i) by ring]
  exact dvd_add (Nat.dvd_of_mod_eq_zero ad.1)
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ad.2) _)

theorem check16 : (exceptions case16 67 256).all (fun p =>
    decide ((27*(48341+59049*p.1)+80)%16777216=0 ∧ p.2%16777216=0))=true := by
  decide +kernel

theorem tail16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j : ℕ} (paid : Paid P (b9 j)) (res : (48341+59049*j)%256=16)
    (fail : ¬ Q P (b9 j)) : 16777216 ∣ 27*(48341+59049*j)+80 := by
  have e : j%256=67 := by
    have v := Nat.mod_add_div (48341+59049*j) 256
    rw [res] at v
    have u : j=67+256*(153*((48341+59049*j)/256)-(35291*j+28882)) := by omega
    omega
  have h : accepts case16 (j/256)≠true := fun hit => fail (branch16 inv paid res hit)
  obtain ⟨p,mem,i,z⟩ := miss (a:=67) (d:=256) h
  have ad := List.all_eq_true.mp check16 _ mem
  simp only [decide_eq_true_eq] at ad
  rw [←e,Nat.mod_add_div] at z
  rw [z,show 27*(48341+59049*(p.1+p.2*i))+80 =
    (27*(48341+59049*p.1)+80)+p.2*(27*59049*i) by ring]
  exact dvd_add (Nat.dvd_of_mod_eq_zero ad.1)
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ad.2) _)

theorem check4 : (exceptions case4 23 128).all (fun p =>
    decide ((27*(48341+59049*p.1)+148)%1048576=0 ∧ p.2%1048576=0))=true := by
  decide +kernel

theorem tail4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {j : ℕ} (paid : Paid P (b9 j)) (res : (48341+59049*j)%128=4)
    (fail : ¬ Q P (b9 j)) : 1048576 ∣ 27*(48341+59049*j)+148 := by
  have e : j%128=23 := by
    have v := Nat.mod_add_div (48341+59049*j) 128
    rw [res] at v
    have u : j=23+128*(25*((48341+59049*j)/128)-(11533*j+9441)) := by omega
    omega
  have h : accepts case4 (j/128)≠true := fun hit => fail (branch4 inv paid res hit)
  obtain ⟨p,mem,i,z⟩ := miss (a:=23) (d:=128) h
  have ad := List.all_eq_true.mp check4 _ mem
  simp only [decide_eq_true_eq] at ad
  rw [←e,Nat.mod_add_div] at z
  rw [z,show 27*(48341+59049*(p.1+p.2*i))+148 =
    (27*(48341+59049*p.1)+148)+p.2*(27*59049*i) by ring]
  exact dvd_add (Nat.dvd_of_mod_eq_zero ad.1)
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ad.2) _)

theorem pair36 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    let u := 2+3*t
    64*u=3*(36+64*t)+20 ∧
    (P (35+64*t) ↔ P (3*u-1)) ∧ (P (36+64*t) ↔ P (4*u-1)) := by
  dsimp only
  have left := shortcutLabel_add_mul_of_eq (k:=6) (r:=35) (y:=5) (c:=2)
    (β:=64) (γ:=9) (u:=1) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have right := shortcutLabel_add_mul_of_eq (k:=4) (r:=36) (y:=7) (c:=1)
    (β:=64) (γ:=12) (u:=4) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  refine ⟨by omega, left.trans (iff_of_eq (congrArg P (by omega))),
    right.trans (iff_of_eq (congrArg P (by omega)))⟩


theorem pair16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    let u := 1+27*t
    512*u=27*(16+512*t)+80 ∧
    (P (15+512*t) ↔ P (6*u-1)) ∧ (P (16+512*t) ↔ P (u+1)) := by
  dsimp only
  have left := shortcutLabel_add_mul_of_eq (k:=8) (r:=15) (y:=5) (c:=4)
    (β:=512) (γ:=162) (u:=2) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have right := shortcutLabel_add_mul_of_eq (k:=9) (r:=16) (y:=2) (c:=3)
    (β:=512) (γ:=27) (u:=1) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  refine ⟨by omega, left.trans (iff_of_eq (congrArg P (by omega))),
    right.trans (iff_of_eq (congrArg P (by omega)))⟩


theorem pair4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    let u := 2+27*t
    128*u=27*(4+128*t)+148 ∧
    (P (3+128*t) ↔ P (u-1)) ∧ (P (4+128*t) ↔ P (u)) := by
  dsimp only
  have left := shortcutLabel_add_mul_of_eq (k:=7) (r:=3) (y:=1) (c:=3)
    (β:=128) (γ:=27) (u:=1) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have right := shortcutLabel_add_mul_of_eq (k:=7) (r:=4) (y:=2) (c:=3)
    (β:=128) (γ:=27) (u:=1) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  refine ⟨by omega, left.trans (iff_of_eq (congrArg P (by omega))),
    right.trans (iff_of_eq (congrArg P (by omega)))⟩

end CollatzConjecture.B09ThreeTails
