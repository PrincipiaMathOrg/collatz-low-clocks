import Collatz.Community.Ledger.Original54HeightOneBook
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Remaining729ThreeChains
open Function Original54HeightOneBook
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

private theorem phase (s p n d : ℕ) (lt : n<d)
    (first : Nat.powMod 2 (770+54*s) d=n)
    (step : (n*Nat.powMod 2 (54*p) d)%d=n) (u : ℕ) :
    ∃ q,(2:ℕ)^(770+54*(s+p*u))=n+d*q := by
  have base : (2:ℕ)^(770+54*s) ≡ n [MOD d] := by
    change _%d=n%d
    rw [←Nat.powMod_def, first, Nat.mod_eq_of_lt lt]
  have period : n*(2:ℕ)^(54*p) ≡ n [MOD d] := by
    change _%d=n%d
    rw [Nat.mul_mod, ←Nat.powMod_def, Nat.mod_eq_of_lt lt, step]
  have all (z : ℕ) : (2:ℕ)^(770+54*(s+p*z)) ≡ n [MOD d] := by
    induction z with
    | zero=>simpa using base
    | succ z ih=>
      rw [show 770+54*(s+p*(z+1))=(770+54*(s+p*z))+54*p by ring,pow_add]
      exact (ih.mul_right _).trans period
  let w:=(2:ℕ)^(770+54*(s+p*u))
  have hm : w%d=n%d := all u
  have h : w%d=n := hm.trans (Nat.mod_eq_of_lt lt)
  exact ⟨w/d,by rw [←h];exact (Nat.mod_add_div w d).symm⟩

def A0 (q : ℕ) := (5884604875+231928233984*q)
def C0 (q : ℕ) := (490383739+19327352832*q)
def B0 (q : ℕ) := (4413453643+173946175488*q)
def N0 (q : ℕ) := (7069499392+278628139008*q)
theorem powers0 (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(4374+6561*u))=N0 q :=
  phase 4374 6561 7069499392 278628139008 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths0 (q : ℕ) :
    shortcutStep^[17] (9*(A0 q)-1)=shortcutStep^[0] (N0 q/8-1) ∧
    shortcutStep^[21] (A0 q)=shortcutStep^[19] (C0 q) ∧
    shortcutStep^[31] (9*(C0 q)-1)=shortcutStep^[31] (9*(B0 q)-1) ∧
    shortcutStep^[18] (B0 q)=shortcutStep^[1] (N0 q/32-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 17 0 52961443874 883687423 2087354105856 34828517376) q
    convert hh using 2 <;> simp only [N0, A0, C0, B0] <;> omega
  · have hh:=lift (by decide +kernel : pair 21 19 5884604875 490383739 231928233984 19327352832) q
    convert hh using 2 <;> simp only [N0, A0, C0, B0] <;> omega
  · have hh:=lift (by decide +kernel : pair 31 31 4413453650 39721082786 173946175488 1565515579392) q
    convert hh using 2 <;> simp only [N0, A0, C0, B0] <;> omega
  · have hh:=lift (by decide +kernel : pair 18 1 4413453643 220921855 173946175488 8707129344) q
    convert hh using 2 <;> simp only [N0, A0, C0, B0] <;> omega

def A1 (q : ℕ) := (315122250187+521838526464*q)
def C1 (q : ℕ) := (132942199339+220150628352*q)
def B1 (q : ℕ) := (93369555604+154618822656*q)
def N1 (q : ℕ) := (378573684736+626913312768*q)
theorem powers1 (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(8748+59049*u))=N1 q :=
  phase 8748 59049 378573684736 626913312768 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths1 (q : ℕ) :
    shortcutStep^[17] (9*(A1 q)-1)=shortcutStep^[0] (N1 q/8-1) ∧
    shortcutStep^[31] (A1 q)=shortcutStep^[25] (9*(C1 q)-1) ∧
    shortcutStep^[10] (C1 q)=shortcutStep^[19] (B1 q) ∧
    shortcutStep^[23] (9*(B1 q)-1)=shortcutStep^[1] (N1 q/32-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 17 0 2836100251682 47321710591 4696546738176 78364164096) q
    convert hh using 2 <;> simp only [N1, A1, C1, B1] <;> omega
  · have hh:=lift (by decide +kernel : pair 31 25 315122250187 1196479794050 521838526464 1981355655168) q
    convert hh using 2 <;> simp only [N1, A1, C1, B1] <;> omega
  · have hh:=lift (by decide +kernel : pair 10 19 132942199339 93369555604 220150628352 154618822656) q
    convert hh using 2 <;> simp only [N1, A1, C1, B1] <;> omega
  · have hh:=lift (by decide +kernel : pair 23 1 840326000435 11830427647 1391569403904 19591041024) q
    convert hh using 2 <;> simp only [N1, A1, C1, B1] <;> omega

def A2 (q : ℕ) := (5265247195+21743271936*q)
def C2 (q : ℕ) := (2340109810+9663676416*q)
def B2 (q : ℕ) := (6325430932+26121388032*q)
def N2 (q : ℕ) := (9488146432+39182082048*q)
theorem powers2 (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(11664+59049*u))=N2 q :=
  phase 11664 59049 9488146432 39182082048 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths2 (q : ℕ) :
    shortcutStep^[18] (A2 q)=shortcutStep^[0] (N2 q/8-1) ∧
    shortcutStep^[19] (9*(A2 q)-1)=shortcutStep^[21] (C2 q) ∧
    shortcutStep^[30] (9*(C2 q)-1)=shortcutStep^[14] (9*(B2 q)-1) ∧
    shortcutStep^[6] (B2 q)=shortcutStep^[0] (N2 q/32-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 18 0 5265247195 1186018303 21743271936 4897760256) q
    convert hh using 2 <;> simp only [N2, A2, C2, B2] <;> omega
  · have hh:=lift (by decide +kernel : pair 19 21 47387224754 2340109810 195689447424 9663676416) q
    convert hh using 2 <;> simp only [N2, A2, C2, B2] <;> omega
  · have hh:=lift (by decide +kernel : pair 30 14 21060988289 56928878387 86973087744 235092492288) q
    convert hh using 2 <;> simp only [N2, A2, C2, B2] <;> omega
  · have hh:=lift (by decide +kernel : pair 6 0 6325430932 296504575 26121388032 1224440064) q
    convert hh using 2 <;> simp only [N2, A2, C2, B2] <;> omega

def A3 (q : ℕ) := (2204254015444+2473901162496*q)
def C3 (q : ℕ) := (2204254015579+2473901162496*q)
def B3 (q : ℕ) := (2479785767371+2783138807808*q)
def N3 (q : ℕ) := (2979102982144+3343537668096*q)
theorem powers3 (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(13122+19683*u))=N3 q :=
  phase 13122 19683 2979102982144 3343537668096 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths3 (q : ℕ) :
    shortcutStep^[22] (9*(A3 q)-1)=shortcutStep^[1] (N3 q/16-1) ∧
    shortcutStep^[25] (A3 q)=shortcutStep^[25] (9*(C3 q)-1) ∧
    shortcutStep^[38] (C3 q)=shortcutStep^[35] (B3 q) ∧
    shortcutStep^[17] (9*(B3 q)-1)=shortcutStep^[0] (N3 q/8-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 22 1 19838286138995 186193936383 22265110462464 208971104256) q
    convert hh using 2 <;> simp only [N3, A3, C3, B3] <;> omega
  · have hh:=lift (by decide +kernel : pair 25 25 2204254015444 19838286140210 2473901162496 22265110462464) q
    convert hh using 2 <;> simp only [N3, A3, C3, B3] <;> omega
  · have hh:=lift (by decide +kernel : pair 38 35 2204254015579 2479785767371 2473901162496 2783138807808) q
    convert hh using 2 <;> simp only [N3, A3, C3, B3] <;> omega
  · have hh:=lift (by decide +kernel : pair 17 0 22318071906338 372387872767 25048249270272 417942208512) q
    convert hh using 2 <;> simp only [N3, A3, C3, B3] <;> omega

def A4 (q : ℕ) := (786700698816033172+1945555039024054272*q)
def C4 (q : ℕ) := (149518849639711051+369768517790072832*q)
def B4 (q : ℕ) := (786700698816033163+1945555039024054272*q)
def N4 (q : ℕ) := (797433864745123840+1972098761547055104*q)
theorem powers4 (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(56133+177147*u))=N4 q :=
  phase 56133 177147 797433864745123840 1972098761547055104 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths4 (q : ℕ) :
    shortcutStep^[26] (9*(A4 q)-1)=shortcutStep^[3] (N4 q/16-1) ∧
    shortcutStep^[40] (A4 q)=shortcutStep^[17] (C4 q) ∧
    shortcutStep^[33] (9*(C4 q)-1)=shortcutStep^[56] (9*(B4 q)-1) ∧
    shortcutStep^[22] (B4 q)=shortcutStep^[0] (N4 q/8-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 26 3 7080306289344298547 49839616546570239 17509995351216488448 123256172596690944) q
    convert hh using 2 <;> simp only [N4, A4, C4, B4] <;> omega
  · have hh:=lift (by decide +kernel : pair 40 17 786700698816033172 149518849639711051 1945555039024054272 369768517790072832) q
    convert hh using 2 <;> simp only [N4, A4, C4, B4] <;> omega
  · have hh:=lift (by decide +kernel : pair 33 56 1345669646757399458 7080306289344298466 3327916660110655488 17509995351216488448) q
    convert hh using 2 <;> simp only [N4, A4, C4, B4] <;> omega
  · have hh:=lift (by decide +kernel : pair 22 0 786700698816033163 99679233093140479 1945555039024054272 246512345193381888) q
    convert hh using 2 <;> simp only [N4, A4, C4, B4] <;> omega

def A5 (q : ℕ) := (138182352474681748+1945555039024054272*q)
def C5 (q : ℕ) := (26262677043020107+369768517790072832*q)
def B5 (q : ℕ) := (138182352474681739+1945555039024054272*q)
def N5 (q : ℕ) := (140067610896105472+1972098761547055104*q)
theorem powers5 (u : ℕ) : ∃ q,(2:ℕ)^(770+54*(115182+177147*u))=N5 q :=
  phase 115182 177147 140067610896105472 1972098761547055104 (by decide) (by decide +kernel) (by decide +kernel) u
theorem paths5 (q : ℕ) :
    shortcutStep^[26] (9*(A5 q)-1)=shortcutStep^[3] (N5 q/16-1) ∧
    shortcutStep^[40] (A5 q)=shortcutStep^[17] (C5 q) ∧
    shortcutStep^[33] (9*(C5 q)-1)=shortcutStep^[56] (9*(B5 q)-1) ∧
    shortcutStep^[22] (B5 q)=shortcutStep^[0] (N5 q/8-1) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh:=lift (by decide +kernel : pair 26 3 1243641172272135731 8754225681006591 17509995351216488448 123256172596690944) q
    convert hh using 2 <;> simp only [N5, A5, C5, B5] <;> omega
  · have hh:=lift (by decide +kernel : pair 40 17 138182352474681748 26262677043020107 1945555039024054272 369768517790072832) q
    convert hh using 2 <;> simp only [N5, A5, C5, B5] <;> omega
  · have hh:=lift (by decide +kernel : pair 33 56 236364093387180962 1243641172272135650 3327916660110655488 17509995351216488448) q
    convert hh using 2 <;> simp only [N5, A5, C5, B5] <;> omega
  · have hh:=lift (by decide +kernel : pair 22 0 138182352474681739 17508451362013183 1945555039024054272 246512345193381888) q
    convert hh using 2 <;> simp only [N5, A5, C5, B5] <;> omega

#print axioms paths0
#print axioms powers0
#print axioms paths1
#print axioms powers1
#print axioms paths2
#print axioms powers2
#print axioms paths3
#print axioms powers3
#print axioms paths4
#print axioms powers4
#print axioms paths5
#print axioms powers5
end CollatzConjecture.Remaining729ThreeChains
