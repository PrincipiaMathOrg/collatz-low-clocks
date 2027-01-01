import Collatz.Community.Ledger.WeightedCentreSevenCentrePrefixNow
import Collatz.Community.Ledger.WeightedCentrePrefixRawFactorNow
import Collatz.Community.Ledger.WeightedCentreRawValuationLiftNow

namespace CollatzConjecture.WeightedCentreSevenCentreRawNow
open Function
open WeightedCentreSevenCentrePrefixNow
open WeightedCentrePrefixRawTransportNow (rot)
open WeightedCentrePrefixRawFactorNow (leg)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreRawValuationLiftNow (whole_raw)
set_option maxHeartbeats 8000000

def JL (c : Case) (n J : ℕ) : ℕ := (rot (bL c)).length*n+m c+(J-j c)
def JU (c : Case) (u J : ℕ) : ℕ := (rot (bU c)).length*u+l c+(J-k c)
def AL (c : Case) (n R prec : ℕ) : ℕ :=
  2^(shiftL c+(rot (bL c)).length*n)*3^(R+o c-(rot (bL c)).count true*n-prec)
def AU (c : Case) (u R prec : ℕ) : ℕ :=
  2^(shiftU c+(rot (bU c)).length*u)*3^(R+p c-(rot (bU c)).count true*u-prec)

/-- Construct literal positive raw contacts at any actual phase index
whose centre has the specified valuation. No existential phase lift is
needed once the caller supplies this divisibility. -/
theorem at_index {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3)
    (hmod : ∀ i, P.x i%1024=120) (hg : ∀ i, g i=9*f i-1)
    (c : Case) (n u R precL precU : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hJ : 10≤J)
    (hRL : (rot (bL c)).count true*n+precL≤R+o c)
    (hRU : (rot (bU c)).count true*u+precU≤R+p c)
    (i : ℕ) (hraw : 3^R∣rho c*P.x i+C c) :
    ∃ w XL XU : ℕ,
        0<w ∧ rho c*P.x i+C c=2^(h c)*3^R*w ∧
        XL+bL c=3^precL*(AL c n R precL*w) ∧
        XU+bU c=3^precU*(AU c u R precU*w) ∧
        1<XL ∧ 1<XU ∧ XL%2=1 ∧ XU%2=1 ∧
        shortcutStep^[JL c n J] XL=f i ∧
        shortcutStep^[JU c u J] XU=9*f i-1 ∧
        shortcutOddCount (JL c n J) XL=q+2-o c+(rot (bL c)).count true*n ∧
        shortcutOddCount (JU c u J) XU=q+4-p c+(rot (bU c)).count true*u := by
  let z := P.x i/1024
  have hx : P.x i=1024*z+120 := by
    have h := Nat.mod_add_div (P.x i) 1024
    rw [hmod i] at h
    dsimp [z]
    omega
  have hy : P.y i=1024*z+123 := by rw [hDiff i,hx]
  obtain ⟨zp,seed,bl,bu⟩ := centred c z
  obtain ⟨fl,cl,fu,cu⟩ := physical_prefix c z
  have hd : 3^R∣2^(h c)*Z c z := by
    rw [←seed,←hx]
    exact hraw
  have cp : Nat.Coprime 3 ((2:ℕ)^(h c)) :=
    (by decide : Nat.Coprime 3 2).pow_right _
  obtain ⟨w,hw⟩ := (cp.pow_left R).dvd_of_dvd_mul_left hd
  have wp : 0<w := by
    by_contra! hh
    have e : w=0 := by omega
    rw [e,mul_zero] at hw
    omega
  have hseed : rho c*P.x i+C c=2^(h c)*3^R*w := by
    rw [hx,seed,hw]
    ring
  rw [hw] at bl bu
  have bl' : 2^(m c)*shortcutStep^[j c] (P.x i)+bL c=
      2^(shiftL c)*3^(o c)*(3^R*w) := by
    rw [hx,fl,bl]
  have bu' : 2^(l c)*shortcutStep^[k c] (P.y i)+bU c=
      2^(shiftU c)*3^(p c)*(3^R*w) := by
    rw [hy,fu,bu]
  have cl' : shortcutOddCount (j c) (P.x i)=o c := by rw [hx,cl]
  have cu' : shortcutOddCount (k c) (P.y i)=p c := by rw [hy,cu]
  obtain ⟨hj,hk,_,_,hbl,hbu,_⟩ := data c
  have uh : shortcutStep^[J] (P.y i)=9*f i-1 := by rw [P.contactY i,hg]
  obtain ⟨XL,bl0,_,lp,lo,lh,lc⟩ := leg (bL c) n R precL (shiftL c) w (P.x i)
    (j c) (m c) J (o c) (q+2) (f i) hbl hn wp (by omega) hRL
    bl' (P.contactX i) cl' (P.countX i)
  obtain ⟨XU,bu0,_,up,uo,uh',uc⟩ := leg (bU c) u R precU (shiftU c) w (P.y i)
    (k c) (l c) J (p c) (q+4) (9*f i-1) hbu hu wp (by omega) hRU
    bu' uh cu' (P.countY i)
  exact ⟨w,XL,XU,wp,hseed,bl0,bu0,lp,up,lo,uo,lh,uh',lc,uc⟩

/-- All eleven selected Pareto prefix maps, hence seven distinct centres, give
whole raw-valuation cylinders with independently chosen terminal precision.
No quotient digit is restricted after the common raw division. -/
theorem whole {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3)
    (hmod : ∀ i, P.x i%1024=120) (hg : ∀ i, g i=9*f i-1)
    (c : Case) (n u R precL precU : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hJ : 10≤J)
    (hRL : (rot (bL c)).count true*n+precL≤R+o c)
    (hRU : (rot (bU c)).count true*u+precU≤R+p c) :
    ∃ r : ℕ, r<3^R ∧ (∀ v : ℕ, 3^R∣rho c*P.x (r+3^R*v)+C c) ∧
      ∀ v : ℕ, ∃ w XL XU : ℕ,
        0<w ∧ rho c*P.x (r+3^R*v)+C c=2^(h c)*3^R*w ∧
        XL+bL c=3^precL*(AL c n R precL*w) ∧
        XU+bU c=3^precU*(AU c u R precU*w) ∧
        1<XL ∧ 1<XU ∧ XL%2=1 ∧ XU%2=1 ∧
        shortcutStep^[JL c n J] XL=f (r+3^R*v) ∧
        shortcutStep^[JU c u J] XU=9*f (r+3^R*v)-1 ∧
        shortcutOddCount (JL c n J) XL=q+2-o c+(rot (bL c)).count true*n ∧
        shortcutOddCount (JU c u J) XU=q+4-p c+(rot (bU c)).count true*u := by
  have hunit : rho c%3≠0 := by cases c <;> decide
  obtain ⟨r,hr,hraw⟩ := whole_raw P (rho c) (C c) R hunit
  refine ⟨r,hr,hraw,?_⟩
  intro v
  exact at_index P hDiff hmod hg c n u R precL precU hn hu hJ hRL hRU
    (r+3^R*v) (hraw v)

#print axioms at_index
#print axioms whole
end CollatzConjecture.WeightedCentreSevenCentreRawNow
