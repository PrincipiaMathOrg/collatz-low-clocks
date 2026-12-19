import Collatz.Community.Ledger.OneFamilySourceClassifier
import Collatz.Community.Ledger.OneFamilySource2828Path
import Collatz.Community.Ledger.OneFamilySourceIncidenceTools

namespace CollatzConjecture.OneFamilySource2828

open TriplingOneFamilySparseRequests (RequestRay source parent Q sparse_iff)
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V)
open OneFamilySourcePathReduction (Live)
open OneFamilySourceClassifier (asRequest asRow)

def Selected (u : ℕ) := u%59049 ≠ 52333 ∧ u%6561 ≠ 5958
def Incidence : Prop := paperRequests.all (OneFamilySourceCandidate.accepts ∘ asRow)=true
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private theorem mod_step (a b k d : ℕ) (h : d ∣ b) : (a+b*k)%d=a%d := by
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd h]
  simp only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

private theorem member {r : RequestRay} {t u : ℕ} (check : Incidence) (mem : r∈paperRequests)
    (hit : parent r t=buyer u) : r ∈ OneFamilySourceCandidate.allowed.map asRequest := by
  have seen := List.all_eq_true.mp check r mem
  have eq : r.parentBase+r.parentStride*t=378082666+339738624*u := hit
  let g:=Nat.gcd 339738624 r.parentStride
  have re : r.parentBase%g=378082666%g :=
    (mod_step _ _ _ g (Nat.gcd_dvd_right ..)).symm.trans
      ((congrArg (fun y : ℕ => y%g) eq).trans (mod_step _ _ _ g (Nat.gcd_dvd_left ..)))
  change (decide (r.parentBase%g≠378082666%g) || decide (asRow r∈OneFamilySourceCandidate.allowed))=true at seen
  have h : asRow r∈OneFamilySourceCandidate.allowed := by
    rcases Bool.or_eq_true_iff.mp seen with impossible|ok
    · exact False.elim ((of_decide_eq_true impossible) re)
    · exact of_decide_eq_true ok
  exact List.mem_map.mpr ⟨asRow r,h,rfl⟩

private theorem row0 (t u : ℕ) (hit : 154+144*t=378082666+339738624*u) : ¬Live (615+576*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 154 144 378082666 339738624 2625573 0 1 2359296 144 1 (0)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 615+576*(2625573+2359296*k)=1512330663+2^10*(1327104*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 10 1512330663 1327104 1076649467 729
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row4 (t u : ℕ) (hit : 55018+34992*t=378082666+339738624*u) : ¬Live (21735+13824*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 55018 34992 378082666 339738624 204984 20 27 262144 1296 252435 (-26)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 21735+13824*(204984+262144*k)=2833720551+2^21*(1728*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 21 2833720551 1728 2154286315 1594323
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row122 (t u : ℕ) (hit : 316810+314928*t=378082666+339738624*u) : ¬Live (83439+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 316810 314928 378082666 339738624 211562 195 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 83439+82944*(211562+262144*k)=17547881967+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 17547881967 162 16884031429 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row124 (t u : ℕ) (hit : 526762+314928*t=378082666+339738624*u) : ¬Live (138735+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 526762 314928 378082666 339738624 124180 114 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 138735+82944*(124180+262144*k)=10300124655+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 10300124655 162 9910462627 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row126 (t u : ℕ) (hit : 421786+314928*t=378082666+339738624*u) : ¬Live (111087+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 421786 314928 378082666 339738624 36799 33 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 111087+82944*(36799+262144*k)=3052367343+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 3052367343 162 2936893825 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row128 (t u : ℕ) (hit : 386794+314928*t=378082666+339738624*u) : ¬Live (101871+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 386794 314928 378082666 339738624 7672 6 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 101871+82944*(7672+262144*k)=636448239+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 636448239 162 612370891 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row130 (t u : ℕ) (hit : 596746+314928*t=378082666+339738624*u) : ¬Live (157167+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 596746 314928 378082666 339738624 182434 168 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 157167+82944*(182434+262144*k)=15131962863+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 15131962863 162 14559508495 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row132 (t u : ℕ) (hit : 351802+314928*t=378082666+339738624*u) : ¬Live (92655+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 351802 314928 378082666 339738624 240689 222 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 92655+82944*(240689+262144*k)=19963801071+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 19963801071 162 19208554363 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row134 (t u : ℕ) (hit : 561754+314928*t=378082666+339738624*u) : ¬Live (147951+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 561754 314928 378082666 339738624 153307 141 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 147951+82944*(153307+262144*k)=12716043759+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 12716043759 162 12234985561 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row136 (t u : ℕ) (hit : 456778+314928*t=378082666+339738624*u) : ¬Live (120303+82944*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 456778 314928 378082666 339738624 65926 60 243 262144 1296 202811 (-188)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 120303+82944*(65926+262144*k)=5468286447+2^27*(162*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 27 5468286447 162 5261416759 129140163
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row476 (t u : ℕ) (hit : 2170090+1259712*t=378082666+339738624*u) : ¬Live (857319+497664*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 2170090 1259712 378082666 339738624 30774 113 243 65536 5184 6203 (-23)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 857319+497664*(30774+65536*k)=15315969255+2^21*(15552*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 21 15315969255 15552 11643696811 1594323
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row488 (t u : ℕ) (hit : 2356714+1259712*t=378082666+339738624*u) : ¬Live (931047+497664*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 2356714 1259712 378082666 339738624 4074 14 243 65536 5184 6203 (-23)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 931047+497664*(4074+65536*k)=2028414183+2^21*(15552*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 21 2028414183 15552 1542066283 1594323
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row2842 (t u : ℕ) (hit : 3114874+2834352*t=378082666+339738624*u) : ¬Live (546919+497664*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 3114874 2834352 378082666 339738624 13677 113 2187 262144 1296 139043 (-1160)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 546919+497664*(13677+262144*k)=6807097447+2^13*(15925248*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 13 6807097447 15925248 5451826948 6561
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row3193 (t u : ℕ) (hit : 1698346+1259712*t=378082666+339738624*u) : ¬Live (670951+497664*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 1698346 1259712 378082666 339738624 5423 19 243 65536 5184 6203 (-23)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 670951+497664*(5423+65536*k)=2699502823+2^21*(15552*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 21 2699502823 15552 2052249643 1594323
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row7461 (t u : ℕ) (hit : 131433130+76527504*t=378082666+339738624*u) (sel : Selected u) : False := by
  obtain ⟨k,_,hu⟩ := OneFamilySourceIncidenceTools.intersection t u 131433130 76527504 378082666 339738624 232332 52333 59049 262144 1296 73113 (-16469)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  have z : u%59049=52333 := by rw [hu,mod_step _ _ _ _ (dvd_refl _)]
  exact sel.1 z
private theorem row10560 (t u : ℕ) (hit : 1781290+1259712*t=378082666+339738624*u) : ¬Live (703719+497664*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 1781290 1259712 378082666 339738624 37247 137 243 65536 5184 6203 (-23)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 703719+497664*(37247+65536*k)=18537194727+2^21*(15552*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 21 18537194727 15552 14092576939 1594323
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row11975 (t u : ℕ) (hit : 383109850+229582512*t=378082666+339738624*u) : ¬Live (830463+497664*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 383109850 229582512 378082666 339738624 98875 66816 177147 262144 1296 24371 (-16469)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 830463+497664*(98875+262144*k)=49207358463+2^23*(15552*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 23 49207358463 15552 28056772960 4782969
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row12217 (t u : ℕ) (hit : 65207530+34012224*t=378082666+339738624*u) (sel : Selected u) : False := by
  obtain ⟨k,_,hu⟩ := OneFamilySourceIncidenceTools.intersection t u 65207530 34012224 378082666 339738624 59522 5958 6561 65536 5184 2657 (-266)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  have z : u%6561=5958 := by rw [hu,mod_step _ _ _ _ (dvd_refl _)]
  exact sel.2 z
private theorem row15957 (t u : ℕ) (hit : 21345706+17006112*t=378082666+339738624*u) : ¬Live (3747943+2985984*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 21345706 17006112 378082666 339738624 123102 6161 6561 131072 2592 2657 (-133)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 3747943+2985984*(123102+131072*k)=367584350311+2^13*(47775744*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 13 367584350311 47775744 294399526660 6561
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row17378 (t u : ℕ) (hit : 5487850+2834352*t=378082666+339738624*u) : ¬Live (5781439+2985984*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 5487850 2834352 378082666 339738624 229912 1917 2187 262144 1296 139043 (-1160)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 5781439+2985984*(229912+262144*k)=686519334847+2^15*(23887872*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 15 686519334847 23887872 412376711054 19683
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row18327 (t u : ℕ) (hit : 24383530+17006112*t=378082666+339738624*u) : ¬Live (25687999+17915904*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 24383530 17006112 378082666 339738624 23754 1188 6561 131072 2592 2657 (-133)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 25687999+17915904*(23754+131072*k)=425600071615+2^15*(71663616*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 15 425600071615 71663616 255648382862 19683
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k
private theorem row18490 (t u : ℕ) (hit : 200204074+102036672*t=378082666+339738624*u) : ¬Live (70304859+35831808*t) := by
  obtain ⟨k,ht,_⟩ := OneFamilySourceIncidenceTools.intersection t u 200204074 102036672 378082666 339738624 24867 7468 19683 65536 5184 22731 (-6827)
    hit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [ht,show 70304859+35831808*(24867+65536*k)=891099874395+2^24*(139968*k) by omega]
  exact OneFamilySourceIncidenceTools.whole_drop 24 891099874395 139968 762123419371 14348907
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) k

theorem owner (check : Incidence) (u : ℕ) (sel : Selected u) (keep : S (buyer u)) :
    Live (issuer u) := by
  obtain ⟨r,mem,t,_,eq,_,live⟩ := sparse_iff.mp keep
  have pos := member check mem eq
  clear mem check keep
  simp only [OneFamilySourceCandidate.allowed,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at pos
  rcases pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (row0 t u eq live)
  · exact False.elim (row4 t u eq live)
  · exact False.elim (row122 t u eq live)
  · exact False.elim (row124 t u eq live)
  · exact False.elim (row126 t u eq live)
  · exact False.elim (row128 t u eq live)
  · exact False.elim (row130 t u eq live)
  · exact False.elim (row132 t u eq live)
  · exact False.elim (row134 t u eq live)
  · exact False.elim (row136 t u eq live)
  · exact False.elim (row476 t u eq live)
  · exact False.elim (row488 t u eq live)
  · change 378082666+339738624*t=378082666+339738624*u at eq
    have same : t=u := by omega
    subst t
    exact live
  · exact False.elim (row2842 t u eq live)
  · exact False.elim (row3193 t u eq live)
  · exact False.elim (row7461 t u eq sel)
  · exact False.elim (row10560 t u eq live)
  · exact False.elim (row11975 t u eq live)
  · exact False.elim (row12217 t u eq sel)
  · exact False.elim (row15957 t u eq live)
  · exact False.elim (row17378 t u eq live)
  · exact False.elim (row18327 t u eq live)
  · exact False.elim (row18490 t u eq live)

theorem pay_selected (verified : Incidence) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ) (sel : Selected u)
    (low : TriplingAgreementBelowWith V P (buyer u)) : Q P (buyer u) := by
  by_cases keep : S (buyer u)
  · exact pay_live inv u (owner verified u sel keep) low
  · apply OneFamilySourcePathReduction.labels inv (trace u)
    intro d issued small
    obtain ⟨_,_,_,_,_,_,pos,mod⟩ := issued.witness
    apply low d pos (by omega)
    let (x : ℕ) : Decidable (S x) := inferInstanceAs (Decidable (_=true))
    change (if S d then d else 9*196609*d)<(if S (buyer u) then buyer u else 9*196609*buyer u)
    rw [ite_eq_right keep]
    split <;> omega

end CollatzConjecture.OneFamilySource2828
